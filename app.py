import base64
import calendar
import copy
import hashlib
import hmac
import json
import os
import random
import re
import secrets
import sqlite3
import string
import threading
import time
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from html import escape as html_escape
from urllib.parse import quote as url_quote, unquote
from flask import Flask, abort, jsonify, request, send_from_directory
import requests

app = Flask(__name__, static_folder=".")

DB_PATH = os.environ.get("GSI_DB_PATH") or ("/var/data/gsi_licenses.db" if os.path.isdir("/var/data") else "/tmp/gsi_licenses.db")
MASTER_PIN = os.environ.get("GSI_MASTER_PIN", "51225875")
KST = timezone(timedelta(hours=9))
DEFAULT_KAKAO = "http://pf.kakao.com/_xoxoxaun/chat"
DEFAULT_TG = "https://t.me/+TzzgYoKCO7I0YmFl"

SYMBOL_MAP = {
    "US100": "NQ=F",
    "XAUUSD": "GC=F",
    "US30": "YM=F",
    "WTI": "CL=F",
    "BTCUSD": "BTC-USD",
    "EURUSD": "EURUSD=X",
    # 2026-12-30: 항셍지수 추가 — Yahoo `^HSI` 실측(5m 282봉·1d 494봉 응답) 채택, `HSI=F`는 Yahoo 404
    "HSI": "^HSI",
}

# MTR(해외선물 시세)이 실제로 지원하는 심볼 — HSI(항셍)는 MTR 404(symbol-not-found·시세 빈값) → Yahoo 폴백
MTR_SUPPORTED_SYMBOLS = {"US100", "XAUUSD", "US30", "WTI", "BTCUSD", "EURUSD"}

# 알림 문구용 종목 표시명 (없으면 심볼 그대로)
SYMBOL_LABELS = {"HSI": "항셍(HSI)"}

MTR_CANDLE_CACHE = {}
MTR_QUOTE_CACHE = {}

MTR_INTERVAL_MAP = {
    "1m": ("M1", 86400 * 1000),
    "5m": ("M5", 86400 * 1000 * 3),
    "15m": ("M15", 86400 * 1000 * 7),
    "60m": ("H1", 86400 * 1000 * 20),
}

# MTR /v1/candles 는 요청 범위가 넓으면 from 쪽부터 최대 100개만 돌려준다.
# → 1회 응답이 100개 상한을 절대 넘지 않게, 청크 폭은 1캔들 길이(bar_ms) × 90캔들(창 안 최대 91개)로 잡는다.
MTR_BAR_MS = {
    "1m": 60 * 1000,
    "5m": 300 * 1000,
    "15m": 900 * 1000,
    "60m": 3600 * 1000,
}
MTR_CHUNK_BARS = 90
MTR_CANDLE_CAP = 100  # MTR /v1/candles 1회 최대 반환 캔들 수 (이상 반환되면 창이 잘린 것)
# 450개 백필에 필요한 거래 시간 + 주말·연휴 휴장 여유. 이보다 더 과거로는 탐색하지 않는다.
MTR_MAX_LOOKBACK_MS = {
    "1m": 5 * 86400 * 1000,    # 450캔들(7.5시간) + 주말·휴장 여유
    "5m": 12 * 86400 * 1000,   # 450캔들(37.5시간) + 주말·연휴
    "15m": 25 * 86400 * 1000,  # 450캔들(112.5시간) + 주말·연휴
    "60m": 60 * 86400 * 1000,  # 450캔들(약 19거래일) + 주말·연휴
}

INTERVAL_MAP = {
    "1m": ("1m", "5d"),
    "5m": ("5m", "5d"),
    "15m": ("15m", "1mo"),
    "60m": ("60m", "1mo"),
    # 2026-12-30: 일봉(1d) 추가 — 2y 범위(약 450~500봉, SMA240·BB60 계산 가능). Yahoo 전용
    # (MTR D1은 1회 100봉 상한이라 450봉 백필에 5회 청크 필요 → 안정적인 Yahoo 일봉 사용)
    "1d": ("1d", "2y"),
}


def get_db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS licenses (
            uid TEXT PRIMARY KEY,
            staff_name TEXT NOT NULL DEFAULT 'GSI 전담팀',
            kakao TEXT NOT NULL DEFAULT 'http://pf.kakao.com/_xoxoxaun/chat',
            tg TEXT NOT NULL DEFAULT 'https://t.me/+TzzgYoKCO7I0YmFl',
            preset TEXT NOT NULL DEFAULT 'alphaview',
            custom_ind TEXT NOT NULL DEFAULT '{}',
            goal_lots REAL NOT NULL DEFAULT 100.0,
            cur_lots REAL NOT NULL DEFAULT 0.0,
            expires_at TEXT NOT NULL,
            locked INTEGER NOT NULL DEFAULT 0,
            created_by TEXT NOT NULL DEFAULT 'MASTER',
            updated_at TEXT NOT NULL,
            display_name TEXT NOT NULL DEFAULT '',
            phone_last4 TEXT NOT NULL DEFAULT '',
            ib_email TEXT NOT NULL DEFAULT '',
            vip_until TEXT NOT NULL DEFAULT ''
        )
        """
    )
    cols = [r[1] for r in conn.execute("PRAGMA table_info(licenses)").fetchall()]
    if "created_by" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN created_by TEXT NOT NULL DEFAULT 'MASTER'")
    # 2026-12-22 관리자 센터 v2: 기존 uid(=고객 접속 링크)는 절대 건드리지 않고 표시용 컬럼만 안전하게 추가
    if "display_name" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN display_name TEXT NOT NULL DEFAULT ''")
    if "phone_last4" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN phone_last4 TEXT NOT NULL DEFAULT ''")
    if "ib_email" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN ib_email TEXT NOT NULL DEFAULT ''")
    # 2027-01-01: 전달 100랏+ 달성 고객 VIP 유지 기간(YYYY-MM-DD, KST 포함일까지). 빈 값 = 기간 유지 없음
    if "vip_until" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN vip_until TEXT NOT NULL DEFAULT ''")
    # 목표 랏수는 전 고객 100.0 고정 (기존 30/50 등도 일괄 100.0 — 누적 랏수 cur_lots 는 보존)
    conn.execute("UPDATE licenses SET goal_lots = 100.0 WHERE goal_lots IS NULL OR goal_lots != 100.0")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS activity_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            staff_id TEXT NOT NULL,
            staff_name TEXT NOT NULL,
            action TEXT NOT NULL,
            detail TEXT NOT NULL,
            created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS presets (
            id TEXT PRIMARY KEY,
            name TEXT NOT NULL,
            ema_fast INTEGER NOT NULL DEFAULT 5,
            ema_slow INTEGER NOT NULL DEFAULT 20,
            band_mult REAL NOT NULL DEFAULT 0.4,
            config_json TEXT NOT NULL DEFAULT '{}',
            created_at TEXT NOT NULL
        )
        """
    )
    pcols = [r[1] for r in conn.execute("PRAGMA table_info(presets)").fetchall()]
    if "config_json" not in pcols:
        conn.execute("ALTER TABLE presets ADD COLUMN config_json TEXT NOT NULL DEFAULT '{}'")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS applications (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            seed TEXT NOT NULL,
            experience TEXT NOT NULL,
            symbols TEXT NOT NULL,
            other_symbols TEXT NOT NULL DEFAULT '',
            other_invest TEXT NOT NULL DEFAULT '',
            name TEXT NOT NULL,
            phone TEXT NOT NULL,
            agreed INTEGER NOT NULL DEFAULT 1,
            source TEXT NOT NULL DEFAULT '',
            created_at TEXT NOT NULL
        )
        """
    )
    acols = [r[1] for r in conn.execute("PRAGMA table_info(applications)").fetchall()]
    if "source" not in acols:
        conn.execute("ALTER TABLE applications ADD COLUMN source TEXT NOT NULL DEFAULT ''")
    if "ip" not in acols:
        conn.execute("ALTER TABLE applications ADD COLUMN ip TEXT DEFAULT ''")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS staff_accounts (
            staff_id TEXT PRIMARY KEY,
            staff_name TEXT NOT NULL,
            passcode TEXT NOT NULL,
            active INTEGER NOT NULL DEFAULT 1,
            updated_at TEXT NOT NULL
        )
        """
    )
    DEFAULT_STAFF = [
        ("제주01", "제주01", "GSI-104821"),
        ("제주02", "제주02", "GSI-209347"),
        ("제주03", "제주03", "GSI-315692"),
        ("제주04", "제주04", "GSI-428105"),
        ("제주05", "제주05", "GSI-537419"),
        ("제주06", "제주06", "GSI-649283"),
        ("제주07", "제주07", "GSI-751904"),
        ("골드스탁01", "골드스탁01", "GSI-812406"),
        ("골드스탁02", "골드스탁02", "GSI-824915"),
        ("골드스탁03", "골드스탁03", "GSI-837264"),
        ("골드스탁04", "골드스탁04", "GSI-849531"),
        ("골드스탁05", "골드스탁05", "GSI-851708"),
        ("골드스탁06", "골드스탁06", "GSI-863942"),
        ("골드스탁07", "골드스탁07", "GSI-875189"),
        ("골드스탁08", "골드스탁08", "GSI-884620"),
        ("골드스탁09", "골드스탁09", "GSI-892057"),
        ("골드스탁10", "골드스탁10", "GSI-905318"),
    ]
    now_iso = datetime.now(KST).isoformat()
    for sid, sname, spass in DEFAULT_STAFF:
        conn.execute(
            "INSERT OR IGNORE INTO staff_accounts (staff_id, staff_name, passcode, active, updated_at) VALUES (?, ?, ?, 1, ?)",
            (sid, sname, spass, now_iso),
        )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS push_settings (
            k TEXT PRIMARY KEY,
            v TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS push_subscriptions (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            actor TEXT NOT NULL,
            endpoint TEXT UNIQUE NOT NULL,
            sub_json TEXT NOT NULL,
            sym TEXT NOT NULL DEFAULT 'US100',
            tf TEXT NOT NULL DEFAULT '5m',
            preset TEXT NOT NULL DEFAULT 'jeju04_bb60_macd',
            last_sig TEXT NOT NULL DEFAULT '',
            enabled INTEGER NOT NULL DEFAULT 1,
            kr_enabled INTEGER NOT NULL DEFAULT 1,
            coin_enabled INTEGER NOT NULL DEFAULT 1,
            futures_enabled INTEGER NOT NULL DEFAULT 1,
            created_at TEXT NOT NULL
        )
        """
    )
    pscols = [r[1] for r in conn.execute("PRAGMA table_info(push_subscriptions)").fetchall()]
    if "kr_enabled" not in pscols:
        conn.execute("ALTER TABLE push_subscriptions ADD COLUMN kr_enabled INTEGER NOT NULL DEFAULT 1")
    if "coin_enabled" not in pscols:
        conn.execute("ALTER TABLE push_subscriptions ADD COLUMN coin_enabled INTEGER NOT NULL DEFAULT 1")
    if "futures_enabled" not in pscols:
        conn.execute("ALTER TABLE push_subscriptions ADD COLUMN futures_enabled INTEGER NOT NULL DEFAULT 1")
    # 2026-12-30: 관리 대상(고객·제주04) 다중 종목·봉 타점 알림 설정
    # - push_subscriptions 는 endpoint UNIQUE(기기 1대 = 1종목·1봉)라서, 한 사람이 여러 종목·봉을 받도록
    #   actor 단위 타깃 목록을 따로 둘다. 발송은 actor의 활성 기기(push_subscriptions.sub_json)로 나간다.
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS push_watch_targets (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            actor TEXT NOT NULL,
            sym TEXT NOT NULL,
            tf TEXT NOT NULL,
            preset TEXT NOT NULL DEFAULT 'jeju04_bb60_macd',
            enabled INTEGER NOT NULL DEFAULT 1,
            last_sig TEXT NOT NULL DEFAULT '',
            created_by TEXT NOT NULL DEFAULT 'MASTER',
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL,
            UNIQUE(actor, sym, tf, preset)
        )
        """
    )
    # 마스터 레이더 일일 고정 픽 (하루 1회·시장별 스냅샷, 이후 재스캔 교체 없음)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS radar_daily_picks (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            pick_date TEXT NOT NULL,
            market TEXT NOT NULL,
            picked_at_kst TEXT NOT NULL,
            items_json TEXT NOT NULL,
            UNIQUE(pick_date, market)
        )
        """
    )
    # 마스터 전용 알림함 (마스터 로그인 화면 전용 · 직원·회원 비노출)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS master_alert_inbox (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            market TEXT NOT NULL,
            title TEXT NOT NULL,
            body TEXT NOT NULL,
            url TEXT DEFAULT '/',
            tag TEXT DEFAULT '',
            is_read INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL
        )
        """
    )
    # 2026-12-23 역할별 사서함 분리: audience(master|public|staff|direct) · target_uid · meta_json
    # - master: 기존 마스터 전용(내부 알림·해외선물 타점 등) / public: 전 직원·전 활성 고객 공개
    # - staff: 직원 공개 / direct: target_uid 고객 1명에게만
    ma_cols = [r[1] for r in conn.execute("PRAGMA table_info(master_alert_inbox)").fetchall()]
    if "audience" not in ma_cols:
        conn.execute("ALTER TABLE master_alert_inbox ADD COLUMN audience TEXT NOT NULL DEFAULT 'master'")
    if "target_uid" not in ma_cols:
        conn.execute("ALTER TABLE master_alert_inbox ADD COLUMN target_uid TEXT NOT NULL DEFAULT ''")
    if "meta_json" not in ma_cols:
        conn.execute("ALTER TABLE master_alert_inbox ADD COLUMN meta_json TEXT NOT NULL DEFAULT '{}'")
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_master_alert_inbox_read_created ON master_alert_inbox (is_read, id DESC)"
    )
    # 역할별 사서함 읽음 기록 (직원·고객은 마스터 is_read 와 분리: actor = CUST:<uid> | STAFF:<staffId>)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS alert_reads (
            actor TEXT NOT NULL,
            alert_id INTEGER NOT NULL,
            read_at TEXT NOT NULL,
            PRIMARY KEY (actor, alert_id)
        )
        """
    )
    # 직원별 카카오·텔레그램 기본 링크 영구 저장(2026-12-23) — 고객 licenses 수정과 완전 분리
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS staff_defaults (
            staff_id TEXT PRIMARY KEY,
            kakao TEXT NOT NULL DEFAULT '',
            tg TEXT NOT NULL DEFAULT '',
            staff_name TEXT NOT NULL DEFAULT '',
            updated_at TEXT NOT NULL
        )
        """
    )
    # 고객 1:1 텔레그램 알림 연결 (@gsi_prodesk_alert_bot · uid PK = 고객 licenses.uid 또는 MASTER)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS customer_telegram_links (
            uid TEXT PRIMARY KEY,
            chat_id TEXT NOT NULL,
            tg_username TEXT DEFAULT '',
            linked_at TEXT NOT NULL,
            active INTEGER NOT NULL DEFAULT 1
        )
        """
    )
    # Telegram /start payload([A-Za-z0-9_-]{1,64})용 짧은 코드 ↔ uid 매핑 (한글·특수문자 uid 안전)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS customer_tg_start_codes (
            code TEXT PRIMARY KEY,
            uid TEXT NOT NULL,
            created_at TEXT NOT NULL
        )
        """
    )
    # 2026-12-23 마스터 전용 이벤트(🎁): 오늘의 맞히기 · 행운의 룰렛 · 주간 미션 · 지급 관리(미리보기)
    # - event_predictions: actor, day_kst, asset(btc|ndx100) 하루 1회 예측 (중복 차단 UNIQUE)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS event_predictions (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            actor TEXT NOT NULL,
            day_kst TEXT NOT NULL,
            asset TEXT NOT NULL,
            pick TEXT NOT NULL,
            created_at TEXT NOT NULL,
            UNIQUE(actor, day_kst, asset)
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_event_predictions_day ON event_predictions (day_kst, asset)"
    )
    # - event_spins: 서버가 고른 룰렛 조각(0~5)과 당첨 라벨 기록 (actor, day_kst, spin_at)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS event_spins (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            actor TEXT NOT NULL,
            day_kst TEXT NOT NULL,
            spin_at TEXT NOT NULL,
            slice_idx INTEGER NOT NULL,
            prize TEXT NOT NULL
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_event_spins_actor_day ON event_spins (actor, day_kst)"
    )
    # - event_tickets: 티켓 원장(+1 예측 참여 · +1 마스터 테스트 · -1 스핀 · +1 보너스 스핀)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS event_tickets (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            actor TEXT NOT NULL,
            day_kst TEXT NOT NULL,
            delta INTEGER NOT NULL,
            reason TEXT NOT NULL,
            created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_event_tickets_actor ON event_tickets (actor)"
    )
    # - event_claims: 지급 관리(미리보기) '지급 완료' 토글 상태
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS event_claims (
            claim_key TEXT PRIMARY KEY,
            paid INTEGER NOT NULL DEFAULT 0,
            updated_at TEXT NOT NULL
        )
        """
    )
    # - event_applications: 2027 신규 4종 이벤트 '이벤트 바로가기' 참여 신청 (전 회원) — 중복 신청 방지 UNIQUE
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS event_applications (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            member_id TEXT NOT NULL,
            member_name TEXT NOT NULL DEFAULT '',
            event_key TEXT NOT NULL,
            event_title TEXT NOT NULL DEFAULT '',
            created_at TEXT NOT NULL,
            status TEXT NOT NULL DEFAULT '신청완료',
            owner_staff TEXT NOT NULL DEFAULT '',
            notified INTEGER NOT NULL DEFAULT 0,
            notified_to TEXT NOT NULL DEFAULT '',
            notify_reason TEXT NOT NULL DEFAULT '',
            notified_at TEXT NOT NULL DEFAULT '',
            UNIQUE(member_id, event_key)
        )
        """
    )
    # 기존 DB 안전 마이그레이션(담당 팀장 텔레그램 알림 기록 컬럼)
    ea_cols = [r[1] for r in conn.execute("PRAGMA table_info(event_applications)").fetchall()]
    for _col, _ddl in (
        ("owner_staff", "TEXT NOT NULL DEFAULT ''"),
        ("notified", "INTEGER NOT NULL DEFAULT 0"),
        ("notified_to", "TEXT NOT NULL DEFAULT ''"),
        ("notify_reason", "TEXT NOT NULL DEFAULT ''"),
        ("notified_at", "TEXT NOT NULL DEFAULT ''"),
    ):
        if _col not in ea_cols:
            conn.execute(f"ALTER TABLE event_applications ADD COLUMN {_col} {_ddl}")
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_event_applications_key ON event_applications (event_key, created_at)"
    )
    # - channel_clicks: /yt·/ig·/blog·/tg(및 /<channel>/<tag>) 리다이렉트 클릭 카운터 (2026-12-24)
    #   IP 등 개인정보 없음 · 통계는 마스터 전용 GET /api/master/channel-clicks
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS channel_clicks (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            channel TEXT NOT NULL,
            code TEXT NOT NULL DEFAULT '',
            clicked_at_kst TEXT NOT NULL,
            date_kst TEXT NOT NULL,
            referer TEXT NOT NULL DEFAULT '',
            ua_kind TEXT NOT NULL DEFAULT ''
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_channel_clicks_date_channel ON channel_clicks (date_kst, channel)"
    )
    # - ad_leads: /apply-ad · /brief-ad 광고 랜딩 전용 접수 테이블 (2026-12-30)
    #   기존 applications(메타_인스타DB)·직원 자동 배분 테이블과 완전히 분리. /api/ad-lead 만 기록한다.
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS ad_leads (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            phone TEXT NOT NULL,
            interests TEXT NOT NULL DEFAULT '',
            src TEXT NOT NULL DEFAULT '',
            user_agent TEXT NOT NULL DEFAULT '',
            ip TEXT NOT NULL DEFAULT '',
            created_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_ad_leads_created_at ON ad_leads (created_at)"
    )
    # 2027-01-01 메타 인스턴트 양식 실시간 웹훅(leadgen) — leadgen_id 기준 idempotent 저장용 컬럼.
    # 기존 행은 빈 문자열 기본값으로 무손실 마이그레이션.
    ad_lead_cols = {r[1] for r in conn.execute("PRAGMA table_info(ad_leads)").fetchall()}
    for _col, _ddl in (
        ("leadgen_id", "TEXT NOT NULL DEFAULT ''"),
        ("form_id", "TEXT NOT NULL DEFAULT ''"),
        ("platform", "TEXT NOT NULL DEFAULT ''"),
        ("ad_id", "TEXT NOT NULL DEFAULT ''"),
        ("campaign_id", "TEXT NOT NULL DEFAULT ''"),
        ("received_via", "TEXT NOT NULL DEFAULT ''"),
    ):
        if _col not in ad_lead_cols:
            conn.execute(f"ALTER TABLE ad_leads ADD COLUMN {_col} {_ddl}")
    conn.execute(
        "CREATE UNIQUE INDEX IF NOT EXISTS idx_ad_leads_leadgen_id ON ad_leads (leadgen_id) WHERE leadgen_id <> ''"
    )
    conn.commit()
    return conn


def init_db():
    """DB 스키마 안전 초기화(하위 호환 별칭). master_alert_inbox 포함 모든 테이블을 CREATE IF NOT EXISTS로 생성한다."""
    conn = get_db()
    conn.close()


def log_activity(staff_id, staff_name, action, detail):
    try:
        conn = get_db()
        conn.execute(
            "INSERT INTO activity_logs (staff_id, staff_name, action, detail, created_at) VALUES (?, ?, ?, ?, ?)",
            (staff_id or "MASTER", staff_name or "캡틴(마스터)", action, detail, datetime.now(KST).strftime("%m-%d %H:%M")),
        )
        conn.commit()
        conn.close()
    except Exception:
        pass


def verify_staff_or_master(staff_id, passcode):
    if passcode == MASTER_PIN:
        return {"role": "master", "staffId": "MASTER", "staffName": "캡틴(마스터)"}
    if not staff_id or not passcode:
        return None
    conn = get_db()
    row = conn.execute(
        "SELECT * FROM staff_accounts WHERE staff_id = ? AND passcode = ? AND active = 1",
        (staff_id.strip(), passcode.strip()),
    ).fetchone()
    conn.close()
    if not row:
        return None
    return {"role": "staff", "staffId": row["staff_id"], "staffName": row["staff_name"]}


def _master_customer_guard(data=None):
    """마스터(관리자) 전용 고객 관리 API 가드.
    반환: (True, None) 마스터 통과 / (False, response) 차단.
    - 마스터: X-Master-Pin 헤더 또는 body.masterPin == MASTER_PIN
    - 직원 인증으로 호출: 403 (마스터 전용)
    - 미인증·잘못된 PIN: 401
    """
    pin = request.headers.get("X-Master-Pin", "")
    if pin and pin == MASTER_PIN:
        return True, None
    payload = data if isinstance(data, dict) else (request.get_json(silent=True) or {})
    body_pin = payload.get("masterPin") or ""
    if body_pin and body_pin == MASTER_PIN:
        return True, None
    staff_id = unquote(request.headers.get("X-Staff-Id", "")).strip() or str(payload.get("staffId") or "").strip()
    passcode = request.headers.get("X-Staff-Pass", "").strip() or str(payload.get("passcode") or "").strip()
    auth = verify_staff_or_master(staff_id, passcode)
    if auth and auth.get("role") == "staff":
        return False, (jsonify(ok=False, error="마스터(관리자) 전용 기능입니다. 직원은 사용할 수 없습니다."), 403)
    return False, (jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401)


def _vip_until_valid(vip_until):
    """vip_until 이 빈 값 또는 YYYY-MM-DD(실제 있는 날짜)인지."""
    v = str(vip_until or "").strip()
    if not v:
        return True
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", v):
        return False
    try:
        datetime.strptime(v, "%Y-%m-%d")
    except ValueError:
        return False
    return True


def _vip_until_active(vip_until, today_kst=None):
    """vip_until(YYYY-MM-DD, KST 포함일까지)이 오늘까지 유효하면 True. 빈 값·형식 오류는 False."""
    v = str(vip_until or "").strip()
    if not v or not _vip_until_valid(v):
        return False
    today = today_kst or datetime.now(KST).strftime("%Y-%m-%d")
    return today <= v


def _vip_until_expiry_end(vip_until):
    """vip_until(YYYY-MM-DD, KST 포함일)의 끝 시각(그날 23:59:59+09:00) isoformat. 빈 값·형식 오류면 None."""
    v = str(vip_until or "").strip()
    if not v or not _vip_until_valid(v):
        return None
    end = datetime.strptime(v, "%Y-%m-%d").replace(hour=23, minute=59, second=59, tzinfo=KST)
    return end.isoformat()


def _vip_until_expiry_bump(expires_at, vip_until):
    """vip_until 을 설정할 때 계정 이용기간(expires_at)이 vip_until 끝(23:59:59 KST)보다 짧으면
    그 끝 시각으로 연장할 새 expires_at isoformat 을 돌려준다. 이미 같거나 길면 None(절대 줄이지 않음)."""
    end_iso = _vip_until_expiry_end(vip_until)
    if not end_iso:
        return None
    try:
        cur = datetime.fromisoformat(str(expires_at or ""))
    except ValueError:
        return None
    if cur.tzinfo is None:
        cur = cur.replace(tzinfo=KST)
    return end_iso if cur < datetime.fromisoformat(end_iso) else None


def _fmt_expires(expires_at):
    """expires_at isoformat → 표시용 'YYYY-MM-DD HH:MM' (row_to_dict 와 동일 형식, KST 기준)."""
    try:
        exp = datetime.fromisoformat(str(expires_at or ""))
    except ValueError:
        return str(expires_at or "")
    if exp.tzinfo is None:
        exp = exp.replace(tzinfo=KST)
    return exp.astimezone(KST).strftime("%Y-%m-%d %H:%M")


def row_to_dict(row, include_private=False):
    now = datetime.now(KST)
    exp = datetime.fromisoformat(row["expires_at"])
    if exp.tzinfo is None:
        exp = exp.replace(tzinfo=KST)
    rem_sec = int((exp - now).total_seconds())
    expired = rem_sec <= 0
    locked = bool(row["locked"])
    active = (not locked) and (not expired)
    reason = ""
    if locked:
        reason = "담당자에 의해 이용이 정지되었습니다."
    elif expired:
        reason = "무료 체험(이용) 기간이 만료되었습니다."
    try:
        custom_ind = json.loads(row["custom_ind"] or "{}")
    except Exception:
        custom_ind = {}
    keys = row.keys()
    cur_lots = float(row["cur_lots"] or 0.0)
    vip_until = (row["vip_until"] or "") if "vip_until" in keys else ""
    vip_by_until = _vip_until_active(vip_until, now.strftime("%Y-%m-%d"))
    out = {
        "uid": row["uid"],
        "staffName": row["staff_name"],
        "kakao": row["kakao"],
        "tg": row["tg"],
        "preset": row["preset"],
        "customInd": custom_ind,
        "goalLots": 100.0,
        "curLots": cur_lots,
        "vip": (cur_lots >= 100.0) or vip_by_until,
        "vipUntil": vip_until,
        "expiresAt": exp.strftime("%Y-%m-%d %H:%M"),
        "remHours": max(0, rem_sec // 3600),
        "locked": locked,
        "expired": expired,
        "active": active,
        "reason": reason,
        "createdBy": row["created_by"] if "created_by" in keys else "MASTER",
        "displayName": (row["display_name"] or "") if "display_name" in keys else "",
        "phoneLast4": (row["phone_last4"] or "") if "phone_last4" in keys else "",
    }
    if include_private:
        out["ibEmail"] = (row["ib_email"] or "") if "ib_email" in keys else ""
    return out


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
INDEX_HTML_PATH = os.path.join(BASE_DIR, "index.html")
APPLY_HTML_PATH = os.path.join(BASE_DIR, "apply.html")
MANIFEST_PATH = os.path.join(BASE_DIR, "manifest.webmanifest")
INDEX_HTML_CACHE = {"mtime": None, "html": ""}
_FILE_ETAG_CACHE = {}


def _etag_of_bytes(data):
    """파일 내용 기반 안정적 ETag(32자 hex). 배포로 내용이 바뀌면 값도 바뀐다."""
    return hashlib.sha256(data).hexdigest()[:32]


def _file_etag(path):
    """mtime/size 기준으로 캐시된 파일 ETag — 파일이 바뀌면 다시 계산한다."""
    st = os.stat(path)
    key = (st.st_mtime_ns, st.st_size)
    cached = _FILE_ETAG_CACHE.get(path)
    if cached and cached[0] == key:
        return cached[1]
    with open(path, "rb") as f:
        etag = _etag_of_bytes(f.read())
    _FILE_ETAG_CACHE[path] = (key, etag)
    return etag


def _apply_revalidate_cache(resp, etag):
    """HTML 문서용: Cache-Control: no-cache + ETag + 조건부 요청(If-None-Match) -> 304.

    no-cache 는 '재검증 후 사용'이라 새 배포가 즉시 반영되면서도,
    내용이 같으면 본문 없이 304 Not Modified 로 응답한다.
    """
    resp.set_etag(etag)
    resp.headers["Cache-Control"] = "no-cache"
    resp.make_conditional(request)
    return resp


def _index_html():
    """index.html을 캐시하되 파일이 바뀌면 다시 읽는다."""
    mtime = os.path.getmtime(INDEX_HTML_PATH)
    if INDEX_HTML_CACHE["mtime"] != mtime:
        with open(INDEX_HTML_PATH, "r", encoding="utf-8") as f:
            INDEX_HTML_CACHE["html"] = f.read()
        INDEX_HTML_CACHE["mtime"] = mtime
    return INDEX_HTML_CACHE["html"]


def _manifest_dict(uid=""):
    with open(MANIFEST_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    uid = (uid or "").strip()
    if uid:
        data["start_url"] = "/?uid=" + url_quote(uid, safe="")
        data["scope"] = "/"
    return data


@app.get("/")
def home():
    uid = (request.args.get("uid") or "").strip()
    preview_ok = _preview_token_valid(request.args.get("preview"))
    html = _index_html()
    if uid and not preview_ok:
        # iOS Safari 홈 화면 추가는 초기 HTML의 <link rel="manifest">를 기준으로 install 하므로
        # 고객 ?uid= 링크로 열렸을 때 서버가 manifest 링크 자체를 ?uid= 포함 URL로 내려준다.
        link_href = "/manifest.json?uid=" + url_quote(uid, safe="")
        html = html.replace(
            'href="/manifest.webmanifest"',
            'href="' + html_escape(link_href, quote=True) + '"',
            1,
        )
        # 컬쳐캐피탈 VIP 분석카드 + 기억할 가격 자동 성적표는 전 회원 공개(서버가 등급별로 잠금 카드 평문 제거)
        # → 고객 화면에서도 카드 섹션·확대 모달은 유지하고, 마스터 전용 이벤트 탭·패널만 제거한다
        html = _strip_customer_event_master_html(html)
    if preview_ok:
        # 회의용 읽기 전용 미리보기(?preview=유효 토큰)일 때만 본문 마커 주입 + 요청 폼/게이트 제거
        html = _apply_preview_mode_html(html)
    resp = app.response_class(html, mimetype="text/html")
    return _apply_revalidate_cache(resp, _etag_of_bytes(html.encode("utf-8")))


# ===========================================================================
# /apply · /apply-preview 공개용 날짜·예시 종목 자동 갱신 (2026-12-29)
# - 서빙 시점에 KST 오늘 날짜와 '공개 1순위' 국내주식 1개만 동적 주입한다.
# - 신청 건수·인원 문구(43,000+ 등)는 정적 HTML 그대로 — 절대 건드리지 않는다.
# - VIP 전용 2번 잠금 카드(한화시스템·메타다오 등)의 종목명·가격·코드는 절대 쓰지 않는다.
#   우선순위: 오늘 고정 픽(radar_daily_picks) 국내주식 1위(고객 공개 순위)
#           → VIP_OVERSEAS_TABS 국내주식 공개 1번 카드(오늘 2026-12-29 삼성SDI) → 폴백 KB금융
# - 2·3위 자리는 고객 Lv.1 화면과 동일하게 'VIP 공개 · ••••' 로만 표시한다.
# ===========================================================================
KST_WEEKDAY_KO = ("월", "화", "수", "목", "금", "토", "일")
APPLY_PUBLIC_FALLBACK_STOCK = {"name": "KB금융", "code": "105560", "price": "143,500원", "change": "0.00%", "changeDir": "flat"}
APPLY_HTML_CACHE = {}
APPLY_KR_DYNAMIC_RE = re.compile(r"<!-- APPLY_KR_DYNAMIC_START -->.*?<!-- APPLY_KR_DYNAMIC_END -->", re.S)


def _apply_pct_parts(change_pct=None, change_dir=None, change_text=None):
    """등락률 표시값 → (큰 글씨, 작은 라벨, 방향 클래스)."""
    val = None
    try:
        if change_pct is not None and str(change_pct).strip() != "":
            val = float(change_pct)
    except Exception:
        val = None
    if val is None and change_text:
        m = re.search(r"[-−+]?\d+(?:\.\d+)?", str(change_text))
        if m:
            try:
                val = float(m.group(0).replace("−", "-"))
            except Exception:
                val = None
    if val is None:
        d = str(change_dir or "").strip().lower()
        if d == "up":
            return "상승", "상승", "up"
        if d == "down":
            return "하락", "하락", "down"
        if d == "flat":
            return "0.00%", "보합", "flat"
        return "-", "", "flat"
    if val > 0:
        return f"+{val:.2f}%", "상승", "up"
    if val < 0:
        return f"−{abs(val):.2f}%", "하락", "down"
    return "0.00%", "보합", "flat"


def _apply_parse_eok(text):
    """'1조 1,403억' 같은 거래대금 표기 → 억 단위 숫자(비교용). 없으면 None."""
    s = str(text or "").replace(",", "")
    m_jo = re.search(r"(\d+(?:\.\d+)?)\s*조", s)
    m_eok = re.search(r"(\d+(?:\.\d+)?)\s*억", s)
    v = 0.0
    if m_jo:
        v += float(m_jo.group(1)) * 10000.0
    if m_eok:
        v += float(m_eok.group(1))
    return v if v > 0 else None


def _apply_public_meta(now=None):
    """공개(비민감) 메타: KST 오늘 날짜 + 공개 1순위 국내주식 1개. 고객 개인정보·잠금 카드·랏수·영업 숫자 없음."""
    now = now or datetime.now(KST)
    if now.tzinfo is None:
        now = now.replace(tzinfo=KST)
    now = now.astimezone(KST)
    dow = KST_WEEKDAY_KO[now.weekday()]
    meta = {
        "ok": True,
        "date": now.strftime("%Y-%m-%d"),
        "dateDot": now.strftime("%Y.%m.%d"),
        "weekday": dow,
        "dateKo": f"{now.month}월 {now.day}일 {dow}요일",
        "krDateLine": f"{now.strftime('%Y.%m.%d')} ({dow}) 09:05 기준",
        "source": "",
        "stock": None,
        "barsTitle": "",
        "bars": [],
    }
    # 1) 오늘 고정 픽(radar_daily_picks) 국내주식 1위 — 고객 화면에도 이름이 공개되는 1순위만 사용
    try:
        conn = get_db()
        try:
            row = conn.execute(
                "SELECT items_json FROM radar_daily_picks WHERE pick_date=? AND market='kr'",
                (meta["date"],),
            ).fetchone()
        finally:
            conn.close()
        if row:
            raw_items = json.loads(row["items_json"] or "[]") or []
            items = [it for it in raw_items if isinstance(it, dict)]
            top = next((it for it in items if int(it.get("rank") or 0) == 1), None)
            if top and str(top.get("name") or "").strip():
                bits = []
                if str(top.get("valueText") or "").strip():
                    bits.append("대금 " + str(top.get("valueText")).strip())
                ref_txt = str(top.get("refPriceText") or "").strip()
                if ref_txt:
                    bits.append("포착가 " + ref_txt)
                pct_text, pct_label, pct_dir = _apply_pct_parts(top.get("chgPct"))
                meta["source"] = "radar_daily_picks"
                meta["stock"] = {
                    "rank": 1,
                    "name": str(top.get("name")).strip(),
                    "code": str(top.get("code") or "").strip(),
                    "meta": " · ".join(bits) or "오늘의 공개 1순위",
                    "figure": pct_text,
                    "figureLabel": pct_label,
                    "figureDir": pct_dir,
                }
                # 거래대금 비교 바(숫자만 · 2·3위 종목명은 내보내지 않음)
                vals = []
                for it in items[:3]:
                    v = _apply_parse_eok(it.get("valueText"))
                    if v:
                        r = int(it.get("rank") or 0) or (len(vals) + 1)
                        vals.append((r, str(it.get("valueText") or "").strip(), v))
                if len(vals) >= 2:
                    vmax = max(x[2] for x in vals)
                    meta["barsTitle"] = "거래대금 비교"
                    meta["bars"] = [
                        {"rank": r, "val": t, "width": max(8, int(round(v / vmax * 100.0)))}
                        for r, t, v in vals
                    ]
    except Exception:
        pass
    # 2) 오늘 고정 픽이 없으면 VIP_OVERSEAS_TABS 국내주식 '공개 1번 카드'만 사용(2번 잠금 카드는 읽지 않는다)
    if not meta["stock"]:
        pick = None
        try:
            kr_tab = next((t for t in VIP_OVERSEAS_TABS if t.get("key") == "kr"), None)
            picks = (kr_tab or {}).get("picks") or []
            pick = next((p for p in picks if int(p.get("rank") or 0) == 1), None)
        except Exception:
            pick = None
        if pick and str(pick.get("name") or "").strip():
            meta["source"] = "vip_public_card_1"
            meta["stock"] = {
                "rank": 1,
                "name": str(pick.get("name") or "").strip(),
                "code": str(pick.get("ticker") or "").strip(),
                "meta": f"{pick.get('market') or '국내주식'} · 오늘의 공개 1순위",
                "figure": str(pick.get("price") or "").replace("원", "").strip(),
                "figureLabel": "원",
                "figureDir": "flat",
            }
    # 3) 최종 폴백 — KB금융
    if not meta["stock"]:
        fb = APPLY_PUBLIC_FALLBACK_STOCK
        meta["source"] = "fallback"
        meta["stock"] = {
            "rank": 1,
            "name": fb["name"],
            "code": fb["code"],
            "meta": "KOSPI · 오늘의 공개 1순위",
            "figure": fb["price"].replace("원", "").strip(),
            "figureLabel": "원",
            "figureDir": "flat",
        }
    if not meta["bars"]:
        # 공개 1순위 1줄 + 2·3위 잠금(고객 Lv.1 화면과 동일) — 목업 빈칸을 공개 범위 안내로 채운다
        meta["barsTitle"] = "공개 범위"
        meta["bars"] = [
            {"rank": 1, "val": "공개", "width": 100},
            {"rank": 2, "val": "VIP", "width": 100, "dim": True},
            {"rank": 3, "val": "VIP", "width": 100, "dim": True},
        ]
    return meta


def _apply_kr_dynamic_html(meta):
    """/apply 국내주식 목업 영역: 공개 1위 1줄 + 2·3위 잠금 표시(+거래대금 바)."""
    stock = meta.get("stock") or {}
    name = html_escape(str(stock.get("name") or ""))
    code = html_escape(str(stock.get("code") or ""))
    stock_meta = html_escape(str(stock.get("meta") or ""))
    pct_dir = str(stock.get("figureDir") or "flat")
    pct_cls = "kr-pct flat" if pct_dir == "flat" else "kr-pct"
    pct_text = html_escape(str(stock.get("figure") or "-"))
    pct_label = html_escape(str(stock.get("figureLabel") or ""))
    rows = [
        '                  <div class="kr-row">',
        '                    <div class="kr-rank">1</div>',
        '                    <div class="kr-info">',
        f'                      <div class="kr-name">{name}<span class="kr-code">{code}</span></div>',
        f'                      <div class="kr-meta">{stock_meta}</div>',
        '                    </div>',
        f'                    <div class="{pct_cls}">{pct_text}<small>{pct_label}</small></div>',
        '                  </div>',
    ]
    for rank in (2, 3):
        rows.extend([
            '                  <div class="kr-row">',
            f'                    <div class="kr-rank">{rank}</div>',
            '                    <div class="kr-info">',
            '                      <div class="kr-name locked">VIP 공개<span class="kr-code">••••</span></div>',
            '                      <div class="kr-meta">VIP 회원 전용 종목</div>',
            '                    </div>',
            '                    <div class="kr-pct locked">VIP<small>전용</small></div>',
            '                  </div>',
        ])
    out = [
        '                <div class="kr-list">',
        *rows,
        '                </div>',
        '                <div class="kr-filter">',
        '                  <div class="kr-filter-t">오늘 적용된 기준</div>',
        '                  <div class="kr-filter-chips">',
        '                    <span>등락률 +1~7%</span>',
        '                    <span>변동폭 8% 이하</span>',
        '                    <span>시가 갭 4% 이하</span>',
        '                  </div>',
        '                </div>',
    ]
    bars = meta.get("bars") or []
    if bars:
        bars_title = html_escape(str(meta.get("barsTitle") or "거래대금 비교"))
        out.append('                <div class="kr-bars">')
        out.append(f'                  <div class="kr-bars-t">{bars_title}</div>')
        for i, bar in enumerate(bars, 1):
            r = int(bar.get("rank") or i)
            w = int(bar.get("width") or 0)
            val = html_escape(str(bar.get("val") or ""))
            fill_cls = "kr-bar-fill dim" if bar.get("dim") else "kr-bar-fill"
            out.append(
                f'                  <div class="kr-bar-row"><span class="kr-bar-name">{r}위</span>'
                f'<div class="kr-bar-track"><div class="{fill_cls}" style="width:{w}%"></div></div>'
                f'<span class="kr-bar-val">{val}</span></div>'
            )
        out.append('                </div>')
    return "\n".join(out)


def _apply_render_html(filename, meta=None):
    """/apply·/apply-preview 정적 HTML 에 KST 오늘 날짜·공개 종목 1개를 서빙 시점에 주입한다."""
    path = os.path.join(BASE_DIR, filename)
    mtime = os.path.getmtime(path)
    cached = APPLY_HTML_CACHE.get(filename)
    if not cached or cached["mtime"] != mtime:
        with open(path, "r", encoding="utf-8") as f:
            cached = {"mtime": mtime, "raw": f.read()}
        APPLY_HTML_CACHE[filename] = cached
    html = cached["raw"]
    meta = meta or _apply_public_meta()
    html = html.replace("__APPLY_DATE_ISO__", meta["date"])
    html = html.replace("__APPLY_DATE_DOT__", meta["dateDot"])
    html = html.replace("__APPLY_DATE_KO__", html_escape(meta["dateKo"]))
    html = html.replace("__APPLY_KR_DATE_LINE__", html_escape(meta["krDateLine"]))
    html = APPLY_KR_DYNAMIC_RE.sub(lambda _m: _apply_kr_dynamic_html(meta), html, count=1)
    return html


@app.get("/api/public/apply-ticker-meta")
def api_public_apply_ticker_meta():
    """공개용 경량 메타(비민감): KST 오늘 날짜 + 공개 1순위 국내주식 1개. 고객 정보·잠금 카드·랏수 없음."""
    resp = jsonify(_apply_public_meta())
    resp.headers["Cache-Control"] = "public, max-age=60"
    return resp


@app.get("/apply")
def apply_page():
    html = _apply_render_html("apply.html")
    resp = app.response_class(html, mimetype="text/html")
    resp.headers.pop("ETag", None)
    return _apply_revalidate_cache(resp, _etag_of_bytes(html.encode("utf-8")))


# 시안 전용 미리보기(/apply-preview): 직원 공유용. 기존 /apply·/api/apply 와 완전히 분리(DB 쓰기 없음).
@app.get("/apply-preview")
def apply_preview_page():
    html = _apply_render_html("apply_preview.html")
    resp = app.response_class(html, mimetype="text/html")
    return _apply_revalidate_cache(resp, _etag_of_bytes(html.encode("utf-8")))


@app.get("/apply-preview/prodesk_chart_mobile.png")
def apply_preview_chart_png():
    return send_from_directory("static_preview", "prodesk_chart_mobile.png", mimetype="image/png")


# 정식 /apply(v8) 차트 실화면 이미지 (기존 /apply-preview 경로도 유지)
@app.get("/apply/prodesk_chart_mobile.png")
def apply_chart_png():
    return send_from_directory("static_preview", "prodesk_chart_mobile.png", mimetype="image/png")


# ===== 광고 랜딩(/apply-ad · /brief-ad) — 기존 본판(/·/apply·기존 API·봇)과 완전 분리 (2026-12-30) =====
# - /apply-ad 신청 폼 → POST /api/ad-lead → ad_leads 전용 테이블 저장 (applications·직원 배분과 무관)
# - /brief-ad CTA → /apply-ad?src=... (기존 ?src= 유지, 없으면 bridge)
AD_LANDING_HTML_CACHE = {}


def _ad_landing_render_html(filename):
    """/apply-ad·/brief-ad 정적 HTML 서빙(mtime 캐시). 동적 주입 없음."""
    path = os.path.join(BASE_DIR, filename)
    mtime = os.path.getmtime(path)
    cached = AD_LANDING_HTML_CACHE.get(filename)
    if not cached or cached["mtime"] != mtime:
        with open(path, "r", encoding="utf-8") as f:
            cached = {"mtime": mtime, "html": f.read()}
        AD_LANDING_HTML_CACHE[filename] = cached
    return cached["html"]


def _ad_landing_page_response(filename):
    html = _ad_landing_render_html(filename)
    resp = app.response_class(html, mimetype="text/html")
    return _apply_revalidate_cache(resp, _etag_of_bytes(html.encode("utf-8")))


@app.get("/apply-ad")
def apply_ad_page():
    return _ad_landing_page_response("apply-ad.html")


@app.get("/brief-ad")
def brief_ad_page():
    return _ad_landing_page_response("brief-ad.html")


# 개인정보처리방침 (Meta 앱 설정의 개인정보처리방침 URL · 광고 랜딩 공용)
@app.get("/privacy")
def privacy_page():
    return _ad_landing_page_response("privacy.html")


# /brief-ad 상단 '오늘 하루 선착순 30명' 게이지용 공개 카운터.
# 개인정보 0건 — 오늘(KST) ad_leads 접수 건수와 정원/잔여만 반환한다.
BRIEF_AD_DAILY_CAP = 30


@app.get("/api/brief-ad/quota")
def brief_ad_quota():
    now_kst = datetime.now(KST)
    start = now_kst.replace(hour=0, minute=0, second=0, microsecond=0)
    end = start + timedelta(days=1)
    conn = get_db()
    try:
        today_count = conn.execute(
            "SELECT COUNT(*) FROM ad_leads WHERE created_at >= ? AND created_at < ?",
            (start.isoformat(timespec="seconds"), end.isoformat(timespec="seconds")),
        ).fetchone()[0]
    finally:
        conn.close()
    today_count = int(today_count or 0)
    cap = BRIEF_AD_DAILY_CAP
    return jsonify(ok=True, todayCount=today_count, cap=cap, remaining=max(0, cap - today_count))


AD_LEAD_SRC_RE = re.compile(r"[^a-z0-9_-]")
AD_LEAD_INTERESTS_CAP = 6


def _ad_lead_sanitize_src(raw):
    return AD_LEAD_SRC_RE.sub("", str(raw or "").strip().lower())[:24]


# 광고 유입코드(src) → 캡틴 알림용 쉬운 한글 라벨 5종. DB 저장값·URL 파라미터(src)는 원본 코드 그대로 유지.
AD_LEAD_SRC_LABELS = {
    "meta_form_kr": "인스타",
    "meta_form_en": "인스타",
    "meta": "인스타",
    "gdn2": "배너",
    "gdn": "배너",
    "demandgen": "디맨드젠",
    "dable": "데이블",
    "direct": "직접",
}


# UA 문자열로 실제 유입 앱 판별(표시 전용). 앱 토큰을 먼저 보고, 그다음 모바일/PC 웹을 가른다.
AD_LEAD_UA_APP_RULES = (
    (("fb_iab", "fban", "fbav", "fbios", "fb4a"), "페이스북 앱"),
    (("instagram",), "인스타 앱"),
    (("youtube",), "유튜브 앱"),
    (("kakaotalk",), "카카오톡"),
    (("naver",), "네이버 앱"),
)


def _ad_lead_direct_label(user_agent):
    low = str(user_agent or "").lower()
    for tokens, app_name in AD_LEAD_UA_APP_RULES:
        if any(t in low for t in tokens):
            return "직접(" + app_name + ")"
    if any(t in low for t in ("mobile", "android", "iphone", "ipad", "ipod")):
        return "직접(모바일 웹)"
    return "직접(PC 웹)"


def _ad_lead_src_label(src, user_agent=""):
    s = str(src or "").strip().lower()
    if not s or s == "direct":
        return _ad_lead_direct_label(user_agent)
    if s in AD_LEAD_SRC_LABELS:
        return AD_LEAD_SRC_LABELS[s]
    for prefix, label in (("meta", "인스타"), ("gdn", "배너"), ("demandgen", "디맨드젠"), ("dable", "데이블")):
        if s.startswith(prefix):
            return label
    return "기타"


@app.post("/api/ad-lead")
def submit_ad_lead():
    """/apply-ad 신청 폼 접수 → ad_leads 전용 테이블(기존 applications·직원 배분과 무관)."""
    data = request.get_json(silent=True) or {}
    name = re.sub(r"\s+", " ", str(data.get("name") or "")).strip()[:40]
    phone_raw = str(data.get("phone") or "").strip()[:24]
    phone_digits = normalize_phone_digits(phone_raw)
    consent = data.get("consent") is True
    raw_interests = data.get("interests")
    if isinstance(raw_interests, str):
        raw_interests = [raw_interests]
    if not isinstance(raw_interests, list):
        raw_interests = []
    interests = []
    for item in raw_interests[:AD_LEAD_INTERESTS_CAP]:
        s = re.sub(r"\s+", " ", str(item or "")).strip()[:40]
        if s and s not in interests:
            interests.append(s)
    raw_src = data.get("src") if data.get("src") is not None else request.args.get("src")
    src = _ad_lead_sanitize_src(raw_src)

    if len(name) < 1:
        return jsonify(ok=False, error="이름을 입력해 주세요."), 400
    if not re.fullmatch(r"\d{9,12}", phone_digits):
        return jsonify(ok=False, error="연락처를 정확히 입력해 주세요."), 400
    if not consent:
        return jsonify(ok=False, error="개인정보 수집·이용 및 상담 연락에 동의해 주세요."), 400

    interests_str = ", ".join(interests)
    ua = (request.headers.get("User-Agent") or "").strip()[:300]
    ip = (get_client_ip() or "")[:64]
    created_at = datetime.now(KST).isoformat(timespec="seconds")

    conn = get_db()
    try:
        cur = conn.execute(
            "INSERT INTO ad_leads (name, phone, interests, src, user_agent, ip, created_at) VALUES (?, ?, ?, ?, ?, ?, ?)",
            (name, phone_raw, interests_str, src, ua, ip, created_at),
        )
        conn.commit()
        lead_id = cur.lastrowid
    finally:
        conn.close()

    # 마스터 개인 텔레그램 1줄 알림 시도 — 실패해도 접수 자체는 성공 처리
    try:
        _master_telegram_send(
            "[광고 DB 신규] " + name + " / " + phone_raw + " / " + (interests_str or "미선택") + " / " + _ad_lead_src_label(src, ua)
        )
    except Exception:
        pass

    return jsonify(ok=True, id=lead_id)


@app.get("/api/master/ad-leads")
def master_ad_leads():
    """MASTER 전용 광고 접수 목록 (최신순). 인증: 기존 _master_customer_guard() (X-Master-Pin)."""
    allowed, denied = _master_customer_guard()
    if not allowed:
        return denied
    try:
        limit = int(request.args.get("limit") or 200)
    except (TypeError, ValueError):
        limit = 200
    limit = max(1, min(limit, 500))
    conn = get_db()
    try:
        total = conn.execute("SELECT COUNT(*) FROM ad_leads").fetchone()[0]
        rows = conn.execute("SELECT * FROM ad_leads ORDER BY id DESC LIMIT ?", (limit,)).fetchall()
    finally:
        conn.close()
    return jsonify(
        ok=True,
        total=total,
        items=[
            {
                "id": r["id"],
                "name": r["name"],
                "phone": r["phone"],
                "interests": r["interests"],
                "src": r["src"],
                "userAgent": r["user_agent"],
                "ip": r["ip"],
                "createdAt": r["created_at"],
                "leadgenId": r["leadgen_id"] if "leadgen_id" in r.keys() else "",
                "formId": r["form_id"] if "form_id" in r.keys() else "",
                "platform": r["platform"] if "platform" in r.keys() else "",
                "adId": r["ad_id"] if "ad_id" in r.keys() else "",
                "campaignId": r["campaign_id"] if "campaign_id" in r.keys() else "",
                "receivedVia": r["received_via"] if "received_via" in r.keys() else "",
            }
            for r in rows
        ],
    )


@app.post("/api/master/ad-leads/delete")
def master_ad_leads_delete():
    """MASTER 전용 광고 접수 행 삭제(테스트·스팸 정리용). body: {id} 또는 {ids: [...]}"""
    data = request.get_json(silent=True) or {}
    allowed, denied = _master_customer_guard(data)
    if not allowed:
        return denied
    ids = data.get("ids")
    if not isinstance(ids, list):
        ids = [data.get("id")] if data.get("id") is not None else []
    clean_ids = []
    for i in ids:
        try:
            clean_ids.append(int(i))
        except (TypeError, ValueError):
            continue
    if not clean_ids:
        return jsonify(ok=False, error="삭제할 id가 필요합니다."), 400
    placeholders = ",".join("?" for _ in clean_ids)
    conn = get_db()
    try:
        cur = conn.execute("DELETE FROM ad_leads WHERE id IN (" + placeholders + ")", clean_ids)
        conn.commit()
        deleted = cur.rowcount
        remaining = conn.execute("SELECT COUNT(*) FROM ad_leads").fetchone()[0]
    finally:
        conn.close()
    return jsonify(ok=True, deletedCount=deleted, remaining=remaining)


# ===== 메타(인스타·페북) 인스턴트 양식 실시간 웹훅 (2027-01-01) =====
# - GET  /api/meta/leadgen-webhook : Meta Webhook 검증 (hub.verify_token == env META_VERIFY_TOKEN)
# - POST /api/meta/leadgen-webhook :
#     (a) Meta 직접 구독: X-Hub-Signature-256 == HMAC-SHA256(env META_APP_SECRET, raw body)
#     (b) Make.com / Zapier / 직접 호출: 헤더 X-Webhook-Secret == env META_WEBHOOK_SECRET (또는 ?secret=)
#   → leadgen_id 기준 idempotent(ad_leads.leadgen_id UNIQUE)로 저장(src='meta_form_kr')
#     → 부족한 상세(이름·전화·관심사)는 Graph API(env META_PAGE_ACCESS_TOKEN)로 조회
#     → 캡틴 산타봇 DM(MASTER_TELEGRAM_CHAT_ID) 1줄 즉시 발송.
#   ※ 시크릿·토큰은 Render 환경변수에서만 읽고 로그·응답에 절대 싣지 않는다.
META_LEADGEN_SRC = "meta_form_kr"
META_LEADGEN_FIELD_NAMES = {
    "id", "leadgen_id", "created_time", "form_id", "ad_id", "adgroup_id", "adset_id",
    "campaign_id", "is_organic", "platform", "page_id", "name", "full_name", "fullname",
    "first_name", "last_name", "phone", "phone_number", "phone_no", "email", "lead_status",
    "interests", "interest", "src", "이름", "전화번호", "관심분야", "성함", "연락처",
}


def _meta_env(name):
    return (os.environ.get(name) or "").strip()


def _meta_leadgen_phone_fmt(raw):
    """+821075514480 / p:+82... / 01075514480 → 010-7551-4480 (표시용)."""
    s = str(raw or "").strip()
    if s.lower().startswith("p:"):
        s = s[2:].strip()
    digits = normalize_phone_digits(s)
    if digits.startswith("82") and len(digits) in (12, 13):
        digits = "0" + digits[2:]
    if re.fullmatch(r"010\d{8}", digits):
        return f"{digits[:3]}-{digits[3:7]}-{digits[7:]}"
    return s[:24]


def _meta_leadgen_parse_field_data(field_data):
    """Graph API field_data([{name, values:[...]}]) → (이름, 전화번호, 관심사 응답 목록)."""
    name = ""
    phone = ""
    answers = []
    for f in field_data or []:
        if not isinstance(f, dict):
            continue
        key = str(f.get("name") or "").strip()
        vals = [str(v).strip() for v in (f.get("values") or []) if str(v).strip()]
        if not vals:
            continue
        val = ", ".join(vals)
        kl = key.lower().replace(" ", "_")
        if not name and (kl in ("full_name", "name", "fullname") or "이름" in key or "성함" in key):
            name = val
        elif not phone and (kl in ("phone_number", "phone", "phone_no") or "phone" in kl or "전화" in key or "연락처" in key):
            phone = val
        elif kl in ("email", "e-mail") or "이메일" in key:
            continue
        else:
            answers.append(val)
    return name, phone, answers


def _meta_leadgen_created_at(created_time):
    """Meta created_time(epoch 초) 또는 ISO 문자열 → KST ISO(초). 실패 시 현재 시각."""
    ct = created_time
    try:
        if isinstance(ct, (int, float)) or (isinstance(ct, str) and re.fullmatch(r"\d{9,12}", ct.strip())):
            return datetime.fromtimestamp(int(float(ct)), KST).isoformat(timespec="seconds")
        if isinstance(ct, str) and ct.strip():
            dt = datetime.fromisoformat(ct.strip().replace("Z", "+00:00"))
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=KST)
            return dt.astimezone(KST).isoformat(timespec="seconds")
    except Exception:
        pass
    return datetime.now(KST).isoformat(timespec="seconds")


def _meta_graph_fetch_lead(leadgen_id):
    """Graph API 로 리드 상세 조회. 반환 (dict|None, error). 토큰은 로그·응답에 남기지 않는다."""
    token = _meta_env("META_PAGE_ACCESS_TOKEN")
    if not token:
        return None, "no_page_token"
    ver = _meta_env("META_GRAPH_VERSION") or "v27.0"
    try:
        resp = requests.get(
            f"https://graph.facebook.com/{ver}/{leadgen_id}",
            params={
                "access_token": token,
                "fields": "id,created_time,form_id,ad_id,adset_id,campaign_id,is_organic,platform,field_data",
            },
            timeout=8,
        )
    except Exception as e:
        return None, f"graph_request_failed:{type(e).__name__}"
    if resp.status_code != 200:
        return None, f"graph_http_{resp.status_code}"
    try:
        data = resp.json()
    except Exception:
        return None, "graph_bad_json"
    if not isinstance(data, dict) or data.get("error"):
        return None, "graph_error"
    return data, ""


def _meta_leadgen_extract_events(payload):
    """Meta 웹훅(object=page, entry[].changes[].value) → value 목록. Make/Zapier/직접 호출 JSON → [payload]."""
    out = []
    if isinstance(payload, dict) and isinstance(payload.get("payload"), (dict, list)) and payload.get("object") is None:
        payload = payload["payload"]
    if isinstance(payload, list):
        items = payload
    elif isinstance(payload, dict) and isinstance(payload.get("entry"), list) and (payload.get("object") == "page" or not payload.get("leadgen_id")):
        for entry in payload["entry"]:
            if not isinstance(entry, dict):
                continue
            changes = entry.get("changes")
            if isinstance(changes, list) and changes:
                for ch in changes:
                    val = ch.get("value") if isinstance(ch, dict) else None
                    if isinstance(val, dict) and (val.get("leadgen_id") or val.get("field_data") or val.get("name")):
                        out.append(val)
            elif isinstance(entry.get("leadgen_id"), str):
                out.append(entry)
        return out
    else:
        items = [payload]
    for it in items:
        if isinstance(it, dict):
            out.append(it)
    return out


def _meta_leadgen_process(payload, via="meta_webhook"):
    """웹훅 payload 를 처리해 leadgen_id 별 결과 목록을 반환한다.
    status: created | duplicate | fetch_failed | invalid"""
    events = _meta_leadgen_extract_events(payload)
    results = []
    for ev in events:
        leadgen_id = str(ev.get("leadgen_id") or ev.get("id") or "").strip()[:64]
        if leadgen_id.startswith("l:"):
            leadgen_id = leadgen_id[2:]
        form_id = str(ev.get("form_id") or "").strip()[:32]
        if form_id.startswith("f:"):
            form_id = form_id[2:]

        # 1) 중복(재전송) 체크 — leadgen_id 기준 idempotent
        if leadgen_id:
            conn = get_db()
            try:
                row = conn.execute("SELECT id FROM ad_leads WHERE leadgen_id = ?", (leadgen_id,)).fetchone()
            finally:
                conn.close()
            if row:
                results.append({"leadgenId": leadgen_id, "status": "duplicate", "id": row["id"]})
                continue

        # 2) payload 안에 이미 상세가 있으면 사용, 없으면 Graph API 조회
        name = ""
        phone = ""
        answers = []
        if isinstance(ev.get("field_data"), list):
            name, phone, answers = _meta_leadgen_parse_field_data(ev.get("field_data"))
        if not name:
            name = str(ev.get("full_name") or ev.get("name") or ev.get("이름") or "").strip()
        if not phone:
            phone = str(ev.get("phone_number") or ev.get("phone") or ev.get("전화번호") or "").strip()
        raw_interests = ev.get("interests") if ev.get("interests") is not None else (ev.get("interest") or ev.get("관심분야"))
        if raw_interests is not None:
            if isinstance(raw_interests, list):
                answers += [str(x).strip() for x in raw_interests if str(x).strip()]
            elif str(raw_interests).strip():
                answers.append(str(raw_interests).strip())
        if not answers:
            # Make/Zapier 등에서 질문 답변을 최상위 키로 풀어 보낸 경우
            for k, v in ev.items():
                if str(k).lower().replace(" ", "_") in META_LEADGEN_FIELD_NAMES:
                    continue
                if isinstance(v, str) and v.strip():
                    answers.append(v.strip())

        platform = str(ev.get("platform") or "").strip()[:16]
        ad_id = str(ev.get("ad_id") or "").strip()[:48]
        campaign_id = str(ev.get("campaign_id") or "").strip()[:48]
        created_time = ev.get("created_time")

        if (not name or not phone) and leadgen_id:
            data, err = _meta_graph_fetch_lead(leadgen_id)
            if data is None:
                results.append({"leadgenId": leadgen_id, "status": "fetch_failed", "error": err})
                continue
            g_name, g_phone, g_answers = _meta_leadgen_parse_field_data(data.get("field_data"))
            name = name or g_name
            phone = phone or g_phone
            if not answers:
                answers = g_answers
            form_id = form_id or str(data.get("form_id") or "").strip()[:32]
            platform = platform or str(data.get("platform") or "").strip()[:16]
            ad_id = ad_id or str(data.get("ad_id") or "").strip()[:48]
            campaign_id = campaign_id or str(data.get("campaign_id") or "").strip()[:48]
            created_time = created_time if created_time is not None else data.get("created_time")

        name = re.sub(r"\s+", " ", name).strip()[:40]
        phone_fmt = _meta_leadgen_phone_fmt(phone)
        interests = []
        for item in answers[:AD_LEAD_INTERESTS_CAP]:
            s = re.sub(r"\s+", " ", str(item or "")).strip()[:40]
            if s and s not in interests:
                interests.append(s)
        if not name or not phone_fmt:
            results.append({"leadgenId": leadgen_id, "status": "invalid", "error": "missing name/phone"})
            continue

        src = META_LEADGEN_SRC
        created_at = _meta_leadgen_created_at(created_time)
        interests_str = ", ".join(interests)

        conn = get_db()
        try:
            cur = conn.execute(
                "INSERT INTO ad_leads (name, phone, interests, src, user_agent, ip, created_at, "
                "leadgen_id, form_id, platform, ad_id, campaign_id, received_via) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (name, phone_fmt, interests_str, src, f"meta-webhook:{via}"[:300], (get_client_ip() or "")[:64], created_at,
                 leadgen_id, form_id, platform, ad_id, campaign_id, via[:24]),
            )
            conn.commit()
            lead_row_id = cur.lastrowid
        except sqlite3.IntegrityError:
            # 동시 재전송 레이스 — 이미 들어간 것으로 처리
            conn.close()
            results.append({"leadgenId": leadgen_id, "status": "duplicate"})
            continue
        finally:
            try:
                conn.close()
            except Exception:
                pass

        # 캡틴 산타봇 DM 1줄 알림 (실패해도 저장은 성공 처리)
        # 캡틴 본인 번호(테스트 제출)이면 앞에 [테스트] 를 붙여 실DB와 혼동되지 않게 한다.
        tg_ok = False
        try:
            tg_tag = "[테스트] " if normalize_phone_digits(phone_fmt) == "01088115875" else ""
            tg_ok, _tg_reason = _master_telegram_send(
                tg_tag + "[광고 DB 신규] " + name + " / " + phone_fmt + " / " + (interests_str or "미선택") + " / " + _ad_lead_src_label(src)
            )
        except Exception:
            tg_ok = False

        results.append({"leadgenId": leadgen_id, "status": "created", "id": lead_row_id, "telegram": bool(tg_ok)})
    return results


@app.get("/api/meta/leadgen-webhook")
def meta_leadgen_webhook_verify():
    """Meta Webhook 검증: hub.mode=subscribe & hub.verify_token == META_VERIFY_TOKEN → hub.challenge 그대로 반환."""
    expected = _meta_env("META_VERIFY_TOKEN")
    mode = request.args.get("hub.mode", "")
    token = request.args.get("hub.verify_token", "")
    challenge = request.args.get("hub.challenge", "")
    if expected and mode == "subscribe" and token and hmac.compare_digest(token, expected):
        return app.response_class(challenge, mimetype="text/plain")
    return jsonify(ok=False, error="forbidden"), 403


@app.post("/api/meta/leadgen-webhook")
def meta_leadgen_webhook_receive():
    """Meta Leadgen Webhook / Make·Zapier POST 수신.
    - Meta 직접: X-Hub-Signature-256 (HMAC-SHA256, META_APP_SECRET) 검증
    - Make/Zapier/직접: X-Webhook-Secret 헤더(또는 ?secret=) == META_WEBHOOK_SECRET
    """
    raw = request.get_data(cache=True) or b""
    app_secret = _meta_env("META_APP_SECRET")
    shared_expected = _meta_env("META_WEBHOOK_SECRET")
    sig = (request.headers.get("X-Hub-Signature-256") or "").strip()
    shared = (request.headers.get("X-Webhook-Secret") or request.args.get("secret") or "").strip()
    sig_ok = False
    if app_secret and sig.startswith("sha256="):
        mac = hmac.new(app_secret.encode("utf-8"), raw, hashlib.sha256).hexdigest()
        sig_ok = hmac.compare_digest("sha256=" + mac, sig)
    shared_ok = bool(shared_expected) and bool(shared) and hmac.compare_digest(shared, shared_expected)
    if not (sig_ok or shared_ok):
        return jsonify(ok=False, error="forbidden"), 403

    payload = request.get_json(silent=True)
    if payload is None:
        try:
            payload = json.loads(raw.decode("utf-8"))
        except Exception:
            return jsonify(ok=False, error="invalid json"), 400

    via = "meta_webhook" if sig_ok else "shared_secret"
    try:
        results = _meta_leadgen_process(payload, via=via)
    except Exception as e:
        app.logger.warning("meta leadgen webhook processing error: %s", type(e).__name__)
        return jsonify(ok=False, error="processing error"), 500

    failed = [r for r in results if r.get("status") == "fetch_failed"]
    body = jsonify(ok=not failed, received=len(results), results=results)
    if failed:
        # Meta 가 같은 leadgen_id 로 재시도한다. (Ad_leads 에는 아직 저장 전 → 재시도 시 정상 처리)
        return body, 500
    return body


# 영문 초단축 유입 링크: /yt · /ig · /blog · /tg → /apply?src=<code>
SHORT_APPLY_CODES = ("yt", "ig", "blog", "tg")

# 리다이렉트 클릭 카운터(2026-12-24): IP · 개인식별 정보는 저장하지 않는다.
# 클릭이 들어올 때마다 channel_clicks 에 1행 기록하되, DB 오류가 나도 리다이렉트는 절대 막지 않는다.
CHANNEL_CLICK_BOT_RE = re.compile(
    r"(bot|crawl|spider|slurp|curl/|wget|python-requests|httpx|headless|preview|scrap|monitor|uptime|facebookexternalhit|embedly|pinterest)",
    re.I,
)


def _channel_click_ua_kind(ua):
    """User-Agent 를 대략 분류(저장용 문자열). 봇/링크 미리보기는 'bot'."""
    u = (ua or "").lower()
    if not u:
        return "other"
    if CHANNEL_CLICK_BOT_RE.search(u):
        return "bot"
    if "youtube" in u:
        return "youtube"
    if "instagram" in u:
        return "instagram"
    if "kakaotalk" in u:
        return "kakaotalk"
    if "telegram" in u:
        return "telegram"
    if "iphone" in u or "ipad" in u or "android" in u or "mobile" in u:
        return "mobile"
    if "windows" in u or "macintosh" in u or "x11" in u or "linux" in u or "cros" in u:
        return "pc"
    return "other"


def _record_channel_click(code):
    """리다이렉트 1건 기록. 실패해도 조용히 넘어감(리다이렉트 무영향)."""
    try:
        code = str(code or "").strip().lower()[:40]
        channel = code.split("-")[0]
        if channel not in SHORT_APPLY_CODES:
            return
        ua = (request.headers.get("User-Agent") or "").strip()
        ref = (request.headers.get("Referer") or "").strip()[:200]
        now = datetime.now(KST)
        conn = sqlite3.connect(DB_PATH, timeout=2.0)
        try:
            conn.execute(
                "CREATE TABLE IF NOT EXISTS channel_clicks ("
                "id INTEGER PRIMARY KEY AUTOINCREMENT, channel TEXT NOT NULL, code TEXT NOT NULL DEFAULT '', "
                "clicked_at_kst TEXT NOT NULL, date_kst TEXT NOT NULL, referer TEXT NOT NULL DEFAULT '', "
                "ua_kind TEXT NOT NULL DEFAULT '')"
            )
            conn.execute(
                "INSERT INTO channel_clicks (channel, code, clicked_at_kst, date_kst, referer, ua_kind) VALUES (?, ?, ?, ?, ?, ?)",
                (
                    channel,
                    code,
                    now.isoformat(timespec="seconds"),
                    now.strftime("%Y-%m-%d"),
                    ref,
                    _channel_click_ua_kind(ua),
                ),
            )
            conn.commit()
        finally:
            conn.close()
    except Exception:
        pass


def _short_apply_redirect(code):
    _record_channel_click(code)
    resp = app.redirect("/apply?src=" + code, code=302)
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.get("/yt")
def short_apply_yt():
    return _short_apply_redirect("yt")


@app.get("/ig")
def short_apply_ig():
    return _short_apply_redirect("ig")


@app.get("/blog")
def short_apply_blog():
    return _short_apply_redirect("blog")


@app.get("/tg")
def short_apply_tg():
    return _short_apply_redirect("tg")


# 동적 단축 유입 링크: /<channel>/<tag> (예: /yt/sm · /yt/sm-01 · /ig/ch-02 · /blog/sy-03)
# channel 이 yt·ig·blog·tg 이고 tag 가 [A-Za-z0-9_-]{1,24} 일 때만 /apply?src=<channel>-<tag> 로 302.
# 그 외는 404 (기존 /yt·/ig·/blog·/tg 및 다른 모든 라우트 무충돌).
SHORT_APPLY_TAG_RE = re.compile(r"^[a-zA-Z0-9_-]{1,24}$")


@app.get("/<channel>/<tag>")
def short_apply_dynamic(channel, tag):
    ch = (channel or "").lower()
    if ch in SHORT_APPLY_CODES and SHORT_APPLY_TAG_RE.fullmatch(tag or ""):
        return _short_apply_redirect(ch + "-" + tag.lower())
    abort(404)


# /api/apply source 정규화: 영문 별칭 → 기존 한글 유입 채널명 (미매핑 값은 그대로 유지)
APPLY_SOURCE_ALIASES = {
    "yt": "유튜브",
    "youtube": "유튜브",
    "ig": "인스타",
    "insta": "인스타",
    "instagram": "인스타",
    "blog": "블로그",
    "naver": "블로그",
    "naverblog": "블로그",
    "tg": "텔레그램",
    "telegram": "텔레그램",
}


# 직원 코드 → 한글명 (영상 제작 직원 3명: 승민 · 치현 · 소영)
APPLY_SOURCE_STAFF = {
    "sm": "승민",
    "ch": "치현",
    "sy": "소영",
}


def normalize_apply_source(raw):
    s = (raw or "").strip()[:60]
    low = s.lower()
    if low in APPLY_SOURCE_ALIASES:
        return APPLY_SOURCE_ALIASES[low]
    # <channel>-<rest> · <channel>_<rest> 동적 태그: yt-sm-01 → 유튜브-승민-01, yt-new1-05 → 유튜브-new1-05
    m = re.match(r"^([A-Za-z0-9]+)[-_](.+)$", s)
    if m:
        ch = APPLY_SOURCE_ALIASES.get(m.group(1).lower())
        if ch:
            rest = m.group(2)
            rm = re.match(r"^([A-Za-z0-9]+)(.*)$", rest)
            staff = APPLY_SOURCE_STAFF.get(rm.group(1).lower()) if rm else None
            if staff:
                return ch + "-" + staff + rm.group(2)
            return ch + "-" + rest
    return s


def get_client_ip():
    xff = request.headers.get("X-Forwarded-For", "")
    if xff:
        first = xff.split(",")[0].strip()
        if first:
            return first
    return (request.remote_addr or "").strip()


def is_valid_apply_name(name):
    compact = re.sub(r"\s+", "", name or "")
    if len(compact) < 2:
        return False
    # 완성형 한글·영문·숫자만 허용 (특수문자/기호, 자모 단독 차단)
    if not re.fullmatch(r"[가-힣a-zA-Z0-9]+", compact):
        return False
    # 완성형 한글 또는 영문이 최소 1자 이상 포함되어야 함
    if not re.search(r"[가-힣a-zA-Z]", compact):
        return False
    return True


def normalize_phone_digits(phone):
    return re.sub(r"\D", "", phone or "")


def is_valid_apply_phone(phone_digits):
    if not re.fullmatch(r"010\d{8}", phone_digits or ""):
        return False
    tail = phone_digits[-8:]
    # 동일 숫자 반복 (01000000000, 01011111111 등)
    if len(set(tail)) == 1:
        return False
    # 앞 4자리=뒤 4자리 반복 (01012341234 등)
    if tail[:4] == tail[4:]:
        return False
    # 명백한 연속/가짜 번호
    fake_tails = {
        "12345678", "01234567", "23456789", "34567890",
        "98765432", "87654321", "76543210", "67890123",
        "00001234", "12340000",
    }
    if tail in fake_tails:
        return False
    return True


@app.post("/api/apply")
def submit_apply():
    data = request.get_json(silent=True) or {}
    seed = (data.get("seed") or "").strip()
    experience = (data.get("experience") or "").strip()
    symbols = data.get("symbols") or []
    other_symbols = (data.get("otherSymbols") or "").strip()
    other_invest = data.get("otherInvest") or []
    name = (data.get("name") or "").strip()
    phone = (data.get("phone") or "").strip()
    agreed = bool(data.get("agreed"))
    source = normalize_apply_source(data.get("source"))
    website = data.get("website")
    raw_elapsed = data.get("elapsedMs")
    try:
        elapsed_ms = float(raw_elapsed)
    except (TypeError, ValueError):
        elapsed_ms = 0

    # 1) 봇/매크로 방어: 허니팟 입력 또는 3초 미만 초고속 제출
    if (website is not None and str(website).strip() != "") or elapsed_ms < 3000:
        return jsonify(ok=False, error="비정상적인 접근이 감지되었습니다. 잠시 후 다시 시도해 주세요."), 400

    # B안(2026-12-24): 시드·매매경험 문항 제거 → 빈 값 허용. 종목·성함·연락처·동의만 필수.
    if not symbols or not name or not phone or not agreed:
        return jsonify(ok=False, error="필수 항목을 모두 입력해 주세요."), 400

    # 2) 허위 이름·비정상 번호 검증
    if not is_valid_apply_name(name):
        return jsonify(ok=False, error="성함을 정확히 입력해 주세요. (한글 또는 영문 2자 이상, 특수문자 불가)"), 400
    phone_digits = normalize_phone_digits(phone)
    if not is_valid_apply_phone(phone_digits):
        return jsonify(ok=False, error="연락처를 정확히 입력해 주세요. (010으로 시작하는 11자리 휴대폰 번호)"), 400

    client_ip = get_client_ip()
    now = datetime.now(KST)
    now_str = now.strftime("%Y-%m-%d %H:%M")
    today_prefix = now.strftime("%Y-%m-%d")

    conn = get_db()
    # 3) 같은 날 동일 전화번호(숫자 정규화 기준) 중복 차단
    today_phones = conn.execute(
        "SELECT phone FROM applications WHERE created_at LIKE ?", (today_prefix + "%",)
    ).fetchall()
    for row in today_phones:
        if normalize_phone_digits(row["phone"]) == phone_digits:
            conn.close()
            return jsonify(ok=False, error="오늘 이미 이 연락처로 신청하셨습니다."), 400

    # 4) 동일 IP 연속 신청 제한: 10분 이내 재신청 또는 같은 날 3회째부터 차단
    if client_ip:
        cutoff_str = (now - timedelta(minutes=10)).strftime("%Y-%m-%d %H:%M")
        recent = conn.execute(
            "SELECT 1 FROM applications WHERE ip = ? AND created_at > ? LIMIT 1",
            (client_ip, cutoff_str),
        ).fetchone()
        if recent:
            conn.close()
            return jsonify(ok=False, error="짧은 시간에 반복 신청이 감지되었습니다. 잠시 후 다시 시도해 주세요."), 429
        today_cnt = conn.execute(
            "SELECT COUNT(*) FROM applications WHERE ip = ? AND created_at LIKE ?",
            (client_ip, today_prefix + "%",),
        ).fetchone()[0]
        if today_cnt >= 2:
            conn.close()
            return jsonify(ok=False, error="오늘 신청 가능 횟수를 초과했습니다. 내일 다시 시도해 주세요."), 429

    sym_str = ", ".join(str(x) for x in symbols)
    inv_str = ", ".join(str(x) for x in other_invest)

    conn.execute(
        """
        INSERT INTO applications (seed, experience, symbols, other_symbols, other_invest, name, phone, agreed, source, ip, created_at)
        VALUES (?, ?, ?, ?, ?, ?, ?, 1, ?, ?, ?)
        """,
        (seed, experience, sym_str, other_symbols, inv_str, name, phone, source, client_ip, now_str),
    )
    conn.commit()
    conn.close()

    # Forward to Google Form so responses automatically land in the linked Google Sheet
    try:
        form_url = "https://docs.google.com/forms/d/e/1FAIpQLSc3u7hw73I6RVUFRUxC0i5vVTnG_Q1HzcnQONV7bFEKDvMbaQ/formResponse"
        payload = [
            ("entry.1999968563", seed),
            ("entry.1326415852", experience),
            ("entry.1535192587", name),
            ("entry.1640122367", phone),
            ("entry.801799607", "개인정보 수집 및 이용에 동의합니다."),
        ]
        for s in symbols:
            mapped = "그 외(다우30·오일·유로 등)" if "그 외" in str(s) else str(s)
            payload.append(("entry.623331288", mapped))
        extra_note = f"{other_symbols} [유입:{source}]".strip() if source else other_symbols
        ip_note = f"[IP: {client_ip}]" if client_ip else "[IP: unknown]"
        extra_note = f"{extra_note} {ip_note}".strip()
        payload.append(("entry.1158469024", extra_note))
        for inv in other_invest:
            payload.append(("entry.1440790549", str(inv)))
        requests.post(form_url, data=payload, timeout=8)
    except Exception:
        pass

    apply_detail = " · ".join(x for x in (name, seed, sym_str) if x)
    log_activity("APPLY", "신규 신청", "3일 체험 신청", apply_detail)
    return jsonify(ok=True)


@app.get("/api/master/applications")
def master_applications():
    pin = request.headers.get("X-Master-Pin", "")
    if pin != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    conn = get_db()
    rows = conn.execute("SELECT * FROM applications ORDER BY id DESC LIMIT 200").fetchall()
    conn.close()
    return jsonify(
        ok=True,
        items=[
            {
                "id": r["id"],
                "seed": r["seed"],
                "experience": r["experience"],
                "symbols": r["symbols"],
                "otherSymbols": r["other_symbols"],
                "otherInvest": r["other_invest"],
                "name": r["name"],
                "phone": r["phone"],
                "source": r["source"] if "source" in r.keys() else "",
                "ip": (r["ip"] or "") if "ip" in r.keys() else "",
                "createdAt": r["created_at"],
            }
            for r in rows
        ],
    )


# MASTER-ONLY 채널 리다이렉트 클릭 통계 (2026-12-24)
# - GET /api/master/channel-clicks?days=30
# - 인증: X-Master-Pin 헤더 == MASTER_PIN (직원 인증 403 · 미인증 401)
# - 응답: totals(최근 N일, 봇 제외) · allTimeTotals · daily(채널별 일별) · byCode · byUaKind · recent
CHANNEL_CLICK_DAYS_MAX = 90


@app.get("/api/master/channel-clicks")
def master_channel_clicks():
    allowed, denied = _master_customer_guard()
    if not allowed:
        return denied
    try:
        days = int(request.args.get("days") or 30)
    except Exception:
        days = 30
    days = max(1, min(CHANNEL_CLICK_DAYS_MAX, days))
    today = datetime.now(KST).date()
    start_date = today - timedelta(days=days - 1)
    start_s = start_date.isoformat()
    today_s = today.isoformat()
    conn = get_db()
    try:
        day_rows = conn.execute(
            "SELECT date_kst, channel, (ua_kind = 'bot') AS is_bot, COUNT(*) AS n "
            "FROM channel_clicks WHERE date_kst BETWEEN ? AND ? "
            "GROUP BY date_kst, channel, is_bot",
            (start_s, today_s),
        ).fetchall()
        code_rows = conn.execute(
            "SELECT channel, code, COUNT(*) AS n, MAX(clicked_at_kst) AS last_click "
            "FROM channel_clicks WHERE date_kst BETWEEN ? AND ? AND ua_kind != 'bot' "
            "GROUP BY channel, code ORDER BY n DESC LIMIT 100",
            (start_s, today_s),
        ).fetchall()
        ua_rows = conn.execute(
            "SELECT ua_kind, COUNT(*) AS n FROM channel_clicks WHERE date_kst BETWEEN ? AND ? "
            "GROUP BY ua_kind ORDER BY n DESC",
            (start_s, today_s),
        ).fetchall()
        all_rows = conn.execute(
            "SELECT channel, COUNT(*) AS n FROM channel_clicks WHERE ua_kind != 'bot' GROUP BY channel"
        ).fetchall()
        recent_rows = conn.execute(
            "SELECT channel, code, clicked_at_kst, referer, ua_kind FROM channel_clicks "
            "WHERE ua_kind != 'bot' ORDER BY id DESC LIMIT 20"
        ).fetchall()
    finally:
        conn.close()

    chans = list(SHORT_APPLY_CODES)
    daily_list = []
    daily_map = {}
    for d in range(days):
        ds = (start_date + timedelta(days=d)).isoformat()
        row = {"date": ds, "total": 0}
        for ch in chans:
            row[ch] = 0
        daily_map[ds] = row
        daily_list.append(row)
    totals = {ch: 0 for ch in chans}
    totals["total"] = 0
    bot_hits = 0
    bot_hits_today = 0
    for r in day_rows:
        ds, ch, is_bot, n = r["date_kst"], r["channel"], r["is_bot"], r["n"]
        if is_bot:
            bot_hits += n
            if ds == today_s:
                bot_hits_today += n
            continue
        row = daily_map.get(ds)
        if row is None or ch not in chans:
            continue
        row[ch] += n
        row["total"] += n
        totals[ch] += n
        totals["total"] += n
    all_time = {ch: 0 for ch in chans}
    all_time["total"] = 0
    for r in all_rows:
        if r["channel"] in chans:
            all_time[r["channel"]] = r["n"]
            all_time["total"] += r["n"]
    today_row = daily_map.get(today_s) or {"date": today_s, "total": 0, **{ch: 0 for ch in chans}}
    return jsonify(
        ok=True,
        generatedAt=datetime.now(KST).isoformat(timespec="seconds"),
        days=days,
        fromDate=start_s,
        toDate=today_s,
        channels=chans,
        totals=totals,
        today=today_row,
        allTimeTotals=all_time,
        botHitsExcluded=bot_hits,
        botHitsExcludedToday=bot_hits_today,
        daily=daily_list,
        byCode=[
            {
                "channel": r["channel"],
                "code": r["code"],
                "clicks": r["n"],
                "lastClickKst": r["last_click"],
            }
            for r in code_rows
        ],
        byUaKind={r["ua_kind"]: r["n"] for r in ua_rows},
        recent=[
            {
                "channel": r["channel"],
                "code": r["code"],
                "clickedAtKst": r["clicked_at_kst"],
                "referer": r["referer"],
                "uaKind": r["ua_kind"],
            }
            for r in recent_rows
        ],
    )


@app.get("/manifest.json")
@app.get("/manifest.webmanifest")
def manifest_file():
    uid = (request.args.get("uid") or "").strip()
    data = _manifest_dict(uid)
    resp = app.response_class(json.dumps(data, ensure_ascii=False, indent=2), mimetype="application/manifest+json")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


@app.get("/icon-192.png")
def icon_192():
    resp = send_from_directory(".", "icon-192.png", mimetype="image/png")
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


@app.get("/icon-512.png")
def icon_512():
    resp = send_from_directory(".", "icon-512.png", mimetype="image/png")
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


# 2026-12-28 2027 신규 4종 이벤트 포스터(마스터 테스트) 이미지 서빙 — 하루 캐시로 Render 대역폭 절감
@app.get("/static_events/<path:filename>")
def static_events_file(filename):
    # 일부 파이썬 환경은 .webp 를 application/octet-stream 으로 보내므로 이미지 MIME 을 명시한다
    mt = "image/webp" if filename.lower().endswith(".webp") else None
    resp = send_from_directory("static_events", filename, mimetype=mt)
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


# 2026-12-28 컬쳐캐피탈 VIP 분석카드(720x900 WebP) 서빙 — 하루 캐시로 Render 대역폭 절감
# - 1번 카드(kb·btc)는 전 회원 공개 → 서명 없이 조회 가능
# - 2번 카드(hanwha·eth)는 VIP 전용 → VIP·마스터·직원 API 응답에만 하루짜리 서명(?k=) URL 을 내려주고,
#   서명 없는 직접 URL 추측 요청은 404 로 차단한다
# 2026-12-29 쿠바 이슈 반영 4장으로 교체 — 공개 1번(삼성SDI·돌핀) / VIP 2번(한화시스템·메타다오)
VIP_CARD_PUBLIC_FILES = ("vip_card_samsungbio.webp", "vip_card_near.webp")
VIP_CARD_GATED_FILES = ("vip_card_lgenergy.webp", "vip_card_strk.webp")


def _vip_card_signature(filename, day=None):
    day = day or datetime.now(KST).strftime("%Y%m%d")
    msg = ("vipcard:" + str(filename) + ":" + str(day)).encode("utf-8")
    return hmac.new(MASTER_PIN.encode("utf-8"), msg, hashlib.sha256).hexdigest()[:20]


def _vip_card_sig_valid(filename, given):
    given = (given or "").strip()
    if not given:
        return False
    today = datetime.now(KST)
    for d in (today, today - timedelta(days=1)):
        if hmac.compare_digest(given, _vip_card_signature(filename, d.strftime("%Y%m%d"))):
            return True
    return False


def _vip_card_signed_url(filename, entitled=False):
    """카드 이미지 요청 경로. 2번 카드는 권한 있는 응답에만 서명(?k=) URL 을 넣는다."""
    path = "/static_vip_cards/" + str(filename)
    if filename in VIP_CARD_GATED_FILES:
        if not entitled:
            return ""
        return path + "?k=" + _vip_card_signature(filename)
    return path


@app.get("/static_vip_cards/<path:filename>")
def static_vip_cards_file(filename):
    if filename in VIP_CARD_GATED_FILES and not _vip_card_sig_valid(filename, request.args.get("k")):
        abort(404)
    mt = "image/webp" if filename.lower().endswith(".webp") else None
    resp = send_from_directory("static_vip_cards", filename, mimetype=mt)
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


@app.after_request
def _no_store_api_responses(resp):
    """실시간/인증 API 응답은 캐시하지 않는다(명시 헤더가 이미 있는 응답은 그대로 둔다)."""
    if request.path.startswith("/api/") and "Cache-Control" not in resp.headers:
        resp.headers["Cache-Control"] = "no-store"
    return resp


@app.get("/api/load")
def load():
    return jsonify(ok=True)


@app.post("/api/staff/login")
def staff_login():
    data = request.get_json(silent=True) or {}
    staff_id = (data.get("staffId") or "").strip()
    passcode = (data.get("passcode") or "").strip()
    auth = verify_staff_or_master(staff_id, passcode)
    if not auth:
        return jsonify(ok=False, error="직원 코드 또는 비밀번호가 올바르지 않거나 차단된 계정입니다."), 401
    log_activity(auth["staffId"], auth["staffName"], "로그인", "시스템 접속")
    return jsonify(ok=True, **auth)


@app.get("/api/master/overview")
def master_overview():
    pin = request.headers.get("X-Master-Pin", "")
    if pin != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    conn = get_db()
    lic_rows = conn.execute("SELECT * FROM licenses ORDER BY updated_at DESC").fetchall()
    log_rows = conn.execute("SELECT * FROM activity_logs ORDER BY id DESC LIMIT 40").fetchall()
    preset_cnt = conn.execute("SELECT COUNT(*) FROM presets").fetchone()[0]
    conn.close()

    items = [row_to_dict(r) for r in lic_rows]
    total = len(items)
    active_cnt = sum(1 for x in items if x["active"])
    by_staff = {}
    for x in items:
        cb = x.get("createdBy") or "MASTER"
        if cb not in by_staff:
            by_staff[cb] = {"staffId": cb, "total": 0, "active": 0, "inactive": 0}
        by_staff[cb]["total"] += 1
        if x["active"]:
            by_staff[cb]["active"] += 1
        else:
            by_staff[cb]["inactive"] += 1

    return jsonify(
        ok=True,
        summary={"total": total, "active": active_cnt, "inactive": total - active_cnt, "presets": preset_cnt},
        byStaff=sorted(by_staff.values(), key=lambda x: x["total"], reverse=True),
        logs=[
            {"staffId": r["staff_id"], "action": r["action"], "detail": r["detail"], "time": r["created_at"]}
            for r in log_rows
        ],
    )


@app.get("/api/master/staff/list")
def master_staff_list():
    pin = request.headers.get("X-Master-Pin", "")
    if pin != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    conn = get_db()
    rows = conn.execute("SELECT * FROM staff_accounts ORDER BY updated_at DESC").fetchall()
    conn.close()
    return jsonify(
        ok=True,
        items=[
            {
                "staffId": r["staff_id"],
                "staffName": r["staff_name"],
                "passcode": r["passcode"],
                "active": bool(r["active"]),
                "updatedAt": r["updated_at"][:16].replace("T", " "),
            }
            for r in rows
        ],
    )


@app.post("/api/master/staff/issue")
def master_staff_issue():
    data = request.get_json(silent=True) or {}
    if data.get("masterPin") != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    staff_id = (data.get("staffId") or "").strip()
    staff_name = (data.get("staffName") or "").strip() or staff_id
    if not staff_id:
        return jsonify(ok=False, error="직원 아이디(코드)를 입력해 주세요."), 400

    code = "".join(random.choices(string.digits, k=6))
    passcode = f"GSI-{code}"
    now = datetime.now(KST).isoformat()
    conn = get_db()
    conn.execute(
        """
        INSERT INTO staff_accounts (staff_id, staff_name, passcode, active, updated_at)
        VALUES (?, ?, ?, 1, ?)
        ON CONFLICT(staff_id) DO UPDATE SET
            staff_name=excluded.staff_name,
            passcode=excluded.passcode,
            active=1,
            updated_at=excluded.updated_at
        """,
        (staff_id, staff_name, passcode, now),
    )
    conn.commit()
    conn.close()
    return jsonify(ok=True, staffId=staff_id, staffName=staff_name, passcode=passcode)


@app.post("/api/master/staff/toggle")
def master_staff_toggle():
    data = request.get_json(silent=True) or {}
    if data.get("masterPin") != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    staff_id = (data.get("staffId") or "").strip()
    action = data.get("action")
    now = datetime.now(KST).isoformat()
    conn = get_db()
    if action == "block":
        conn.execute("UPDATE staff_accounts SET active = 0, updated_at = ? WHERE staff_id = ?", (now, staff_id))
    elif action == "reissue":
        passcode = "GSI-" + "".join(random.choices(string.digits, k=6))
        conn.execute("UPDATE staff_accounts SET active = 1, passcode = ?, updated_at = ? WHERE staff_id = ?", (passcode, now, staff_id))
    conn.commit()
    conn.close()
    return jsonify(ok=True)


@app.get("/api/presets")
def list_presets():
    conn = get_db()
    rows = conn.execute("SELECT * FROM presets ORDER BY created_at ASC").fetchall()
    conn.close()
    out = []
    for r in rows:
        try:
            cfg = json.loads(r["config_json"] or "{}") if "config_json" in r.keys() else {}
        except Exception:
            cfg = {}
        out.append({
            "id": r["id"],
            "name": r["name"],
            "emaFast": r["ema_fast"],
            "emaSlow": r["ema_slow"],
            "bandMult": r["band_mult"],
            "config": cfg,
        })
    return jsonify(ok=True, items=out)


@app.post("/api/admin/preset/add")
def add_preset():
    data = request.get_json(silent=True) or {}
    auth = verify_staff_or_master(data.get("staffId", ""), data.get("passcode", ""))
    if not auth:
        return jsonify(ok=False, error="유효한 직원 인증이 필요합니다."), 401
    name = (data.get("name") or "").strip()
    if not name:
        return jsonify(ok=False, error="지표 이름을 입력해 주세요."), 400
    pid = "p_" + datetime.now(KST).strftime("%Y%m%d%H%M%S")
    ema_fast = max(2, int(data.get("emaFast", 5)))
    ema_slow = max(3, int(data.get("emaSlow", 20)))
    band_mult = max(0.0, float(data.get("bandMult", 0.4)))
    cfg = data.get("config") or {}
    conn = get_db()
    conn.execute(
        "INSERT INTO presets (id, name, ema_fast, ema_slow, band_mult, config_json, created_at) VALUES (?, ?, ?, ?, ?, ?, ?)",
        (pid, name, ema_fast, ema_slow, band_mult, json.dumps(cfg, ensure_ascii=False), datetime.now(KST).isoformat()),
    )
    conn.commit()
    conn.close()
    log_activity(auth["staffId"], auth["staffName"], "지표 추가", f"{name}")
    return jsonify(ok=True, item={"id": pid, "name": name, "emaFast": ema_fast, "emaSlow": ema_slow, "bandMult": band_mult, "config": cfg})


@app.get("/api/license")
def get_license():
    uid = request.args.get("uid", "").strip()
    if not uid:
        # No public access without staff auth or customer uid
        return jsonify(ok=True, requireStaffAuth=True, active=False)
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    if not row:
        return jsonify(
            ok=True,
            active=False,
            locked=True,
            uid=uid,
            reason="등록되지 않았거나 만료된 고객 코드입니다.",
        )
    return jsonify(ok=True, requireStaffAuth=False, **row_to_dict(row))


@app.get("/api/admin/list")
def admin_list():
    staff_id = unquote(request.headers.get("X-Staff-Id", ""))
    passcode = request.headers.get("X-Staff-Pass", "")
    auth = verify_staff_or_master(staff_id, passcode)
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401
    is_master = auth["role"] == "master"
    conn = get_db()
    if is_master:
        rows = conn.execute("SELECT * FROM licenses ORDER BY updated_at DESC").fetchall()
    else:
        rows = conn.execute(
            "SELECT * FROM licenses WHERE created_by = ? ORDER BY updated_at DESC",
            (auth["staffId"],),
        ).fetchall()
    conn.close()
    # 직원 응답에는 ib_email(마스터 전용 내부 필드)을 절대 싣지 않는다
    return jsonify(ok=True, items=[row_to_dict(r, include_private=is_master) for r in rows])


def _validate_staff_link(raw, field_label="링크"):
    """직원 카톡/텔레그램 기본 링크 검증·정규화. 빈 값 허용, http(s) URL만 허용(javascript: 등 차단).
    반환: (ok, value, error)"""
    s = str(raw or "").strip()
    if not s:
        return True, "", ""
    if len(s) > 500:
        return False, "", f"{field_label}는 500자 이하로 입력해 주세요."
    if re.search(r"\s", s):
        return False, "", f"{field_label}에 공백이 있습니다."
    low = s.lower()
    if low.startswith("http://") or low.startswith("https://"):
        rest = s.split("://", 1)[1]
        host = rest.split("/", 1)[0]
        if not rest or not host or "." not in host:
            return False, "", f"{field_label} 주소 형식을 확인해 주세요."
        return True, s, ""
    # 위험한 스킴·기타 프로토콜 차단 (javascript:, data:, vbscript:, file: 등)
    if "://" in s or ":" in s.split("/", 1)[0]:
        return False, "", f"{field_label}는 http:// 또는 https:// 주소만 사용할 수 있습니다."
    host = s.split("/", 1)[0]
    if "." in host and re.fullmatch(r"[A-Za-z0-9.-]+", host):
        return True, "https://" + s, ""
    return False, "", f"{field_label}는 http:// 또는 https:// 주소만 사용할 수 있습니다."


def _staff_defaults_row(conn, staff_id):
    return conn.execute("SELECT * FROM staff_defaults WHERE staff_id = ?", (staff_id,)).fetchone()


def _upsert_staff_defaults(conn, staff_id, staff_name=None, kakao=None, tg=None):
    """staff_defaults 업서트. None 필드는 기존 값 유지(첫 저장이면 최근 licenses 행에서 시드)."""
    now = datetime.now(KST).isoformat()
    cur = _staff_defaults_row(conn, staff_id)
    if cur is not None:
        base_kakao = cur["kakao"] or ""
        base_tg = cur["tg"] or ""
        base_name = cur["staff_name"] or ""
    else:
        prev = conn.execute(
            "SELECT kakao, tg, staff_name FROM licenses WHERE created_by = ? ORDER BY updated_at DESC LIMIT 1",
            (staff_id,),
        ).fetchone()
        base_kakao = (prev["kakao"] if prev is not None else "") or ""
        base_tg = (prev["tg"] if prev is not None else "") or ""
        base_name = (prev["staff_name"] if prev is not None else "") or ""
    new_kakao = base_kakao if kakao is None else kakao
    new_tg = base_tg if tg is None else tg
    new_name = (staff_name or "").strip() or base_name
    conn.execute(
        """
        INSERT INTO staff_defaults (staff_id, kakao, tg, staff_name, updated_at)
        VALUES (?, ?, ?, ?, ?)
        ON CONFLICT(staff_id) DO UPDATE SET
            kakao = excluded.kakao,
            tg = excluded.tg,
            staff_name = excluded.staff_name,
            updated_at = excluded.updated_at
        """,
        (staff_id, new_kakao, new_tg, new_name, now),
    )
    return {"kakao": new_kakao, "tg": new_tg, "staff_name": new_name, "updated_at": now}


@app.get("/api/admin/defaults")
def admin_defaults():
    """고객 발급 화면 기본값(직원이 저장한 카톡/텔레그램 링크·담당명) 자동 입력용.
    우선순위: 1) staff_defaults(영구 저장) 2) 아직 저장 행이 없을 때만 최근 licenses 행 3) 기본 링크.
    """
    staff_id = unquote(request.headers.get("X-Staff-Id", ""))
    passcode = request.headers.get("X-Staff-Pass", "")
    auth = verify_staff_or_master(staff_id, passcode)
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401
    conn = get_db()
    sd = _staff_defaults_row(conn, auth["staffId"])
    prev = conn.execute(
        "SELECT * FROM licenses WHERE created_by = ? ORDER BY updated_at DESC LIMIT 1",
        (auth["staffId"],),
    ).fetchone()
    conn.close()
    if sd is not None:
        kakao = (sd["kakao"] or "").strip() or DEFAULT_KAKAO
        tg = (sd["tg"] or "").strip() or DEFAULT_TG
        staff_name = (sd["staff_name"] or "").strip() or (
            prev["staff_name"] if prev is not None and prev["staff_name"] else "GSI 전담팀"
        )
        saved = True
        updated_at = sd["updated_at"] or ""
    else:
        kakao = prev["kakao"] if prev is not None and prev["kakao"] else DEFAULT_KAKAO
        tg = prev["tg"] if prev is not None and prev["tg"] else DEFAULT_TG
        staff_name = prev["staff_name"] if prev is not None and prev["staff_name"] else "GSI 전담팀"
        saved = False
        updated_at = ""
    return jsonify(
        ok=True,
        kakao=kakao,
        tg=tg,
        staffName=staff_name,
        preset=(prev["preset"] if prev is not None and prev["preset"] else "alphaview"),
        saved=saved,
        updatedAt=updated_at,
    )


@app.post("/api/admin/defaults")
def admin_defaults_save():
    """직원 각자 카톡/텔레그램 기본 링크 영구 저장(staff_defaults).
    - 직원·마스터 인증(X-Staff-Id/Pass 헤더 또는 body staffId/passcode)
    - 빈 값 허용(기본 링크로 되돌림), http(s) 주소만 허용(javascript: 등 400)
    - 부분 저장 지원(kakao 만 / tg 만 보내도 나머지는 기존 값 유지)
    """
    data = request.get_json(silent=True) or {}
    staff_id = unquote(request.headers.get("X-Staff-Id", "")).strip() or str(data.get("staffId") or "").strip()
    passcode = request.headers.get("X-Staff-Pass", "").strip() or str(data.get("passcode") or "").strip()
    auth = verify_staff_or_master(staff_id, passcode)
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401
    has_kakao = "kakao" in data
    has_tg = "tg" in data
    if not has_kakao and not has_tg:
        return jsonify(ok=False, error="저장할 카카오톡/텔레그램 링크를 입력해 주세요."), 400
    kakao_val = None
    tg_val = None
    if has_kakao:
        ok_link, val, err = _validate_staff_link(data.get("kakao"), "카카오톡 상담 링크")
        if not ok_link:
            return jsonify(ok=False, error=err), 400
        kakao_val = val
    if has_tg:
        ok_link, val, err = _validate_staff_link(data.get("tg"), "텔레그램 채널 링크")
        if not ok_link:
            return jsonify(ok=False, error=err), 400
        tg_val = val
    conn = get_db()
    try:
        res = _upsert_staff_defaults(
            conn, auth["staffId"], staff_name=auth.get("staffName") or "", kakao=kakao_val, tg=tg_val
        )
        conn.commit()
    finally:
        conn.close()
    log_activity(auth["staffId"], auth["staffName"], "기본 링크 저장", "카톡/텔레그램 기본 링크 저장")
    return jsonify(
        ok=True,
        kakao=res["kakao"] or DEFAULT_KAKAO,
        tg=res["tg"] or DEFAULT_TG,
        staffName=res["staff_name"] or auth.get("staffName") or "GSI 전담팀",
        updatedAt=res["updated_at"],
        saved=True,
    )


@app.post("/api/admin/save")
def admin_save():
    """고객 등록 (관리자 센터 v2).
    - 입력: 고객 이름(displayName) + 전화번호 뒷 4자리(phoneLast4)
    - 신규 uid = "g" + secrets.token_hex(4) (직원 코드·이름이 주소창에 노출되지 않는 짧은 랜덤 코드)
    - 동일 담당자·이름·뒷4자리 재등록은 기존 uid(기존 링크)와 누적 랏수·IB 이메일·프리셋을 100% 보존
    - 기존 고객 uid 는 절대 변경하지 않음
    - 등록 시 기본 3일 체험 · 목표 100 Lot 고정 자동 생성 (기간 변경은 고객 목록에서만)
    """
    data = request.get_json(silent=True) or {}
    auth = verify_staff_or_master(data.get("staffId", ""), data.get("passcode", ""))
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401

    display_name = re.sub(r"\s+", " ", str(data.get("displayName") or data.get("display_name") or "").strip())
    phone_last4 = str(data.get("phoneLast4") or data.get("phone_last4") or "").strip()
    if not display_name:
        return jsonify(ok=False, error="고객 이름을 입력해 주세요."), 400
    if len(display_name) > 40:
        return jsonify(ok=False, error="고객 이름은 40자 이하로 입력해 주세요."), 400
    if re.search(r"[/\\?#%&]", display_name):
        return jsonify(ok=False, error="고객 이름에 사용할 수 없는 문자가 있습니다."), 400
    if not re.fullmatch(r"\d{4}", phone_last4):
        return jsonify(ok=False, error="전화번호 뒷 4자리를 숫자 4자리로 입력해 주세요."), 400

    conn = get_db()
    staff_name = str(data.get("staffName") or "").strip()
    if not staff_name:
        sd_prev = _staff_defaults_row(conn, auth["staffId"])
        if sd_prev is not None and (sd_prev["staff_name"] or "").strip():
            staff_name = sd_prev["staff_name"].strip()
    if not staff_name:
        prev = conn.execute(
            "SELECT staff_name FROM licenses WHERE created_by = ? AND staff_name != '' ORDER BY updated_at DESC LIMIT 1",
            (auth["staffId"],),
        ).fetchone()
        staff_name = (prev["staff_name"] if prev is not None else "") or "GSI 전담팀"
    # 카톡/텔레그램 링크: 명시값이 있으면 검증 후 사용 + 직원 기본 링크로 자동 기억(staff_defaults)
    # 빈 값이면 1) 직원이 저장한 기본 링크(staff_defaults) 2) 기본 링크 순으로 채운다.
    sd_row = _staff_defaults_row(conn, auth["staffId"])
    raw_kakao = str(data.get("kakao") or "").strip()
    raw_tg = str(data.get("tg") or "").strip()
    if raw_kakao:
        ok_link, raw_kakao, err = _validate_staff_link(raw_kakao, "카카오톡 상담 링크")
        if not ok_link:
            conn.close()
            return jsonify(ok=False, error=err), 400
    if raw_tg:
        ok_link, raw_tg, err = _validate_staff_link(raw_tg, "텔레그램 채널 링크")
        if not ok_link:
            conn.close()
            return jsonify(ok=False, error=err), 400
    if raw_kakao:
        kakao = raw_kakao
    elif sd_row is not None and (sd_row["kakao"] or "").strip():
        kakao = sd_row["kakao"].strip()
    else:
        kakao = DEFAULT_KAKAO
    if raw_tg:
        tg = raw_tg
    elif sd_row is not None and (sd_row["tg"] or "").strip():
        tg = sd_row["tg"].strip()
    else:
        tg = DEFAULT_TG
    preset = str(data.get("preset") or "").strip() or "alphaview"

    now = datetime.now(KST)
    expires_at = (now + timedelta(days=3)).isoformat()
    # 같은 담당자·이름·뒷4자리 재등록은 기존 고객으로 본다 (기존 uid·링크 보존)
    existing = conn.execute(
        "SELECT * FROM licenses WHERE created_by = ? AND display_name = ? AND phone_last4 = ? ORDER BY updated_at DESC LIMIT 1",
        (auth["staffId"], display_name, phone_last4),
    ).fetchone()
    if existing is not None:
        # 기존 uid·누적 랏수·IB 이메일·프리셋 보존, 3일 체험만 재시작
        uid = existing["uid"]
        conn.execute(
            "UPDATE licenses SET staff_name = ?, kakao = ?, tg = ?, display_name = ?, phone_last4 = ?, "
            "goal_lots = 100.0, expires_at = ?, locked = 0, updated_at = ? WHERE uid = ?",
            (staff_name, kakao, tg, display_name, phone_last4, expires_at, now.isoformat(), uid),
        )
    else:
        # 신규 고객: 주소창에 직원 코드·이름이 보이지 않도록 짧은 랜덤 uid 발급 (충돌 방지)
        uid = "g" + secrets.token_hex(4)
        while conn.execute("SELECT 1 FROM licenses WHERE uid = ?", (uid,)).fetchone() is not None:
            uid = "g" + secrets.token_hex(4)
        conn.execute(
            "INSERT INTO licenses (uid, staff_name, kakao, tg, preset, custom_ind, goal_lots, cur_lots, expires_at, locked, created_by, updated_at, display_name, phone_last4, ib_email) "
            "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, ?, ?, ?, '')",
            (uid, staff_name, kakao, tg, preset, "{}", 100.0, 0.0, expires_at, auth["staffId"], now.isoformat(), display_name, phone_last4),
        )
    # 발급 시 명시한 카톡/텔레그램 링크는 직원 기본 링크(staff_defaults)로 자동 기억 — 이후 시간이 지나도 되돌아가지 않는다.
    if raw_kakao or raw_tg:
        _upsert_staff_defaults(
            conn,
            auth["staffId"],
            staff_name=staff_name,
            kakao=raw_kakao if raw_kakao else None,
            tg=raw_tg if raw_tg else None,
        )
    conn.commit()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    log_activity(auth["staffId"], auth["staffName"], "고객 등록", f"{display_name} ({phone_last4}) · 3일")
    return jsonify(ok=True, item=row_to_dict(row, include_private=(auth["role"] == "master")))


@app.post("/api/admin/toggle")
def admin_toggle():
    data = request.get_json(silent=True) or {}
    auth = verify_staff_or_master(data.get("staffId", ""), data.get("passcode", ""))
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401
    uid = (data.get("uid") or "").strip()
    action = data.get("action")
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if not row:
        conn.close()
        return jsonify(ok=False, error="not found"), 404
    if auth["role"] != "master" and row["created_by"] != auth["staffId"]:
        conn.close()
        return jsonify(ok=False, error="본인이 등록한 고객만 제어할 수 있습니다."), 403
    now = datetime.now(KST)
    if action == "set_lots":
        # 직원 화면의 수동 랏수 입력은 폐지 — IB 자동 동기화(/api/master/set_lots · 마스터 전용)만 허용
        conn.close()
        return jsonify(ok=False, error="수동 랏수 변경은 마스터 전용입니다. (IB 자동 연동 /api/master/set_lots)"), 403
    if action == "lock":
        conn.execute("UPDATE licenses SET locked = 1, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action == "unlock":
        conn.execute("UPDATE licenses SET locked = 0, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action in ("extend3", "extend7", "extend30"):
        add_d = 3 if action == "extend3" else (7 if action == "extend7" else 30)
        new_exp = (now + timedelta(days=add_d)).isoformat()
        conn.execute("UPDATE licenses SET locked = 0, expires_at = ?, updated_at = ? WHERE uid = ?", (new_exp, now.isoformat(), uid))
    elif action == "set_days":
        # 고객 목록의 '기간 변경 ▾' (1/3/7/14/30일) — 고르면 즉시 반영
        try:
            add_d = int(data.get("days"))
        except Exception:
            add_d = 0
        if add_d not in (1, 3, 7, 14, 30):
            conn.close()
            return jsonify(ok=False, error="이용 기간은 1·3·7·14·30일만 선택할 수 있습니다."), 400
        new_exp = (now + timedelta(days=add_d)).isoformat()
        conn.execute("UPDATE licenses SET locked = 0, expires_at = ?, updated_at = ? WHERE uid = ?", (new_exp, now.isoformat(), uid))
        conn.commit()
        conn.close()
        log_activity(auth["staffId"], auth["staffName"], "이용 기간 변경", f"{uid} → {add_d}일")
        return jsonify(ok=True, expiresAt=new_exp[:16].replace("T", " "))
    else:
        conn.close()
        return jsonify(ok=False, error="unknown action"), 400
    conn.commit()
    conn.close()
    log_activity(auth["staffId"], auth["staffName"], "상태 변경", f"{uid} → {action}")
    return jsonify(ok=True)


# ============================================================================
# MASTER-ONLY 고객 관리 API (관리자 센터 v2)
# - /api/master/customer/update : 표시 이름·뒷4자리·IB 이메일 수정 (uid 절대 불변)
# - /api/master/customer/delete : 고객 삭제 (직원 호출 403)
# - /api/master/set_lots        : IB 자동 동기화 스크립트용 랏수 반영 (직원 호출 403)
# - 인증: X-Master-Pin 헤더 또는 body.masterPin == MASTER_PIN (마스터 전용)
# ============================================================================
@app.post("/api/master/set_lots")
def master_set_lots():
    """마스터 전용 랏수 반영 API (IB 자동 동기화 스크립트가 호출).
    body: {uid} 또는 {ibEmail} 또는 {items:[{uid|ibEmail, curLots}]}, curLots 필수.
    선택: vipUntil (YYYY-MM-DD 또는 "") — 함께 보내면 VIP 유지 기한도 같이 저장한다(기존 호출 100% 호환).
    """
    data = request.get_json(silent=True) or {}
    allowed, denied = _master_customer_guard(data)
    if not allowed:
        return denied

    def _apply_lot(conn, item, now_iso):
        if not isinstance(item, dict):
            return {"ok": False, "error": "잘못된 요청 형식입니다."}
        uid = str(item.get("uid") or "").strip()
        ib_email = str(item.get("ibEmail") or item.get("ib_email") or "").strip()
        if not uid and not ib_email:
            return {"ok": False, "error": "uid 또는 ibEmail이 필요합니다."}
        row = None
        if uid:
            row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
        if row is None and ib_email:
            row = conn.execute(
                "SELECT * FROM licenses WHERE LOWER(ib_email) = LOWER(?) ORDER BY updated_at DESC LIMIT 1",
                (ib_email,),
            ).fetchone()
        if row is None:
            return {"ok": False, "uid": uid, "ibEmail": ib_email, "error": "not found"}
        raw = item.get("curLots", item.get("cur_lots"))
        try:
            cur_lots = max(0.0, float(raw))
        except Exception:
            return {"ok": False, "uid": row["uid"], "error": "curLots 숫자가 아닙니다."}
        has_vip_until = ("vipUntil" in item) or ("vip_until" in item)
        vip_until = (row["vip_until"] or "") if "vip_until" in row.keys() else ""
        if has_vip_until:
            raw_vu = item.get("vipUntil") if "vipUntil" in item else item.get("vip_until")
            vip_until = str(raw_vu or "").strip()
            if vip_until and not _vip_until_valid(vip_until):
                return {"ok": False, "uid": row["uid"], "error": "vipUntil 은 YYYY-MM-DD 형식이어야 합니다."}
        bump = None
        if has_vip_until:
            conn.execute(
                "UPDATE licenses SET cur_lots = ?, goal_lots = 100.0, vip_until = ?, updated_at = ? WHERE uid = ?",
                (cur_lots, vip_until, now_iso, row["uid"]),
            )
            # 2027-01-01: vipUntil 을 함께 저장할 때 계정 이용기간이 vipUntil 23:59:59(KST)보다 짧으면 그 끝까지 연장(줄이지는 않음). locked 는 그대로.
            bump = _vip_until_expiry_bump(row["expires_at"], vip_until)
            if bump:
                conn.execute(
                    "UPDATE licenses SET expires_at = ?, updated_at = ? WHERE uid = ?",
                    (bump, now_iso, row["uid"]),
                )
        else:
            conn.execute(
                "UPDATE licenses SET cur_lots = ?, goal_lots = 100.0, updated_at = ? WHERE uid = ?",
                (cur_lots, now_iso, row["uid"]),
            )
        return {"ok": True, "uid": row["uid"], "curLots": cur_lots, "goalLots": 100.0,
                "vip": (cur_lots >= 100.0) or _vip_until_active(vip_until, now_iso[:10]), "vipUntil": vip_until,
                "expiresAt": _fmt_expires(bump or row["expires_at"]), "expiresExtended": bool(bump)}

    now_iso = datetime.now(KST).isoformat()
    conn = get_db()
    items = data.get("items")
    if isinstance(items, list):
        results = [_apply_lot(conn, it, now_iso) for it in items]
        conn.commit()
        conn.close()
        ok_n = sum(1 for r in results if r.get("ok"))
        log_activity("MASTER", "캡틴(마스터)", "랏수 자동 반영", f"{ok_n}/{len(results)}건")
        return jsonify(ok=True, updated=ok_n, results=results)
    res = _apply_lot(conn, data, now_iso)
    if res.get("ok"):
        conn.commit()
    conn.close()
    if res.get("ok"):
        log_activity("MASTER", "캡틴(마스터)", "랏수 자동 반영", f"{res['uid']} → {res['curLots']:.1f} Lot")
        return jsonify({**res, "ok": True})
    status = 404 if res.get("error") == "not found" else 400
    return jsonify(res), status


@app.post("/api/master/set_vip_until")
def master_set_vip_until():
    """마스터 전용 VIP 유지 기한(vip_until, YYYY-MM-DD 또는 "") 설정 API.
    body: {uid, vipUntil} 또는 {items:[{uid, vipUntil}]}. 직원 403 · 미인증 401.
    cur_lots 는 건드리지 않는다.
    """
    data = request.get_json(silent=True) or {}
    allowed, denied = _master_customer_guard(data)
    if not allowed:
        return denied

    def _apply_vu(conn, item, now_iso):
        if not isinstance(item, dict):
            return {"ok": False, "error": "잘못된 요청 형식입니다."}
        uid = str(item.get("uid") or "").strip()
        if not uid:
            return {"ok": False, "error": "uid가 필요합니다."}
        row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
        if row is None:
            return {"ok": False, "uid": uid, "error": "not found"}
        raw_vu = item.get("vipUntil") if "vipUntil" in item else item.get("vip_until")
        vip_until = str(raw_vu or "").strip()
        if vip_until and not _vip_until_valid(vip_until):
            return {"ok": False, "uid": row["uid"], "error": "vipUntil 은 YYYY-MM-DD 형식이어야 합니다."}
        conn.execute(
            "UPDATE licenses SET vip_until = ?, updated_at = ? WHERE uid = ?",
            (vip_until, now_iso, row["uid"]),
        )
        # 2027-01-01: vipUntil 기한이 계정 이용기간(expires_at)보다 길면 계정도 vipUntil 23:59:59(KST)까지 연장(이미 길면 유지). locked 는 그대로.
        bump = _vip_until_expiry_bump(row["expires_at"], vip_until)
        if bump:
            conn.execute(
                "UPDATE licenses SET expires_at = ?, updated_at = ? WHERE uid = ?",
                (bump, now_iso, row["uid"]),
            )
        cur_lots = float(row["cur_lots"] or 0.0)
        return {"ok": True, "uid": row["uid"], "curLots": cur_lots, "vipUntil": vip_until,
                "vip": (cur_lots >= 100.0) or _vip_until_active(vip_until, now_iso[:10]),
                "expiresAt": _fmt_expires(bump or row["expires_at"]), "expiresExtended": bool(bump)}

    now_iso = datetime.now(KST).isoformat()
    conn = get_db()
    items = data.get("items")
    if isinstance(items, list):
        results = [_apply_vu(conn, it, now_iso) for it in items]
        conn.commit()
        conn.close()
        ok_n = sum(1 for r in results if r.get("ok"))
        log_activity("MASTER", "캡틴(마스터)", "VIP 유지 기한 설정", f"{ok_n}/{len(results)}건")
        return jsonify(ok=True, updated=ok_n, results=results)
    res = _apply_vu(conn, data, now_iso)
    if res.get("ok"):
        conn.commit()
    conn.close()
    if res.get("ok"):
        log_activity("MASTER", "캡틴(마스터)", "VIP 유지 기한 설정", f"{res['uid']} → {res['vipUntil'] or '-'}")
        return jsonify({**res, "ok": True})
    status = 404 if res.get("error") == "not found" else 400
    return jsonify(res), status


@app.post("/api/master/customer/update")
def master_customer_update():
    """마스터 전용 고객 정보 수정 (display_name / phone_last4 / ib_email). uid는 절대 변경하지 않는다."""
    data = request.get_json(silent=True) or {}
    allowed, denied = _master_customer_guard(data)
    if not allowed:
        return denied
    uid = str(data.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="uid가 필요합니다."), 400
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if row is None:
        conn.close()
        return jsonify(ok=False, error="not found"), 404
    cur = row_to_dict(row, include_private=True)
    display_name = cur["displayName"]
    phone_last4 = cur["phoneLast4"]
    ib_email = cur["ibEmail"]
    if "displayName" in data or "display_name" in data:
        raw_name = data.get("displayName") if "displayName" in data else data.get("display_name")
        display_name = re.sub(r"\s+", " ", str(raw_name or "").strip())
        if len(display_name) > 40:
            conn.close()
            return jsonify(ok=False, error="고객 이름은 40자 이하로 입력해 주세요."), 400
    if "phoneLast4" in data or "phone_last4" in data:
        raw_last4 = data.get("phoneLast4") if "phoneLast4" in data else data.get("phone_last4")
        phone_last4 = str(raw_last4 or "").strip()
        if phone_last4 and not re.fullmatch(r"\d{4}", phone_last4):
            conn.close()
            return jsonify(ok=False, error="전화번호 뒷 4자리는 숫자 4자리여야 합니다."), 400
    if "ibEmail" in data or "ib_email" in data:
        raw_email = data.get("ibEmail") if "ibEmail" in data else data.get("ib_email")
        ib_email = str(raw_email or "").strip()
        if ib_email and ("@" not in ib_email or " " in ib_email or len(ib_email) > 120):
            conn.close()
            return jsonify(ok=False, error="IB 이메일 형식이 올바르지 않습니다."), 400
    conn.execute(
        "UPDATE licenses SET display_name = ?, phone_last4 = ?, ib_email = ?, updated_at = ? WHERE uid = ?",
        (display_name, phone_last4, ib_email, datetime.now(KST).isoformat(), uid),
    )
    conn.commit()
    row2 = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    log_activity("MASTER", "캡틴(마스터)", "고객 정보 수정", f"{uid} → {display_name or uid} ({phone_last4 or '-'}) · ib:{ib_email or '-'}")
    return jsonify(ok=True, item=row_to_dict(row2, include_private=True))


@app.post("/api/master/customer/delete")
def master_customer_delete():
    """마스터 전용 고객 삭제 (프론트 2중 confirm 후 호출). 직원 호출 시 403."""
    data = request.get_json(silent=True) or {}
    allowed, denied = _master_customer_guard(data)
    if not allowed:
        return denied
    uid = str(data.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="uid가 필요합니다."), 400
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if row is None:
        conn.close()
        return jsonify(ok=False, error="not found"), 404
    conn.execute("DELETE FROM licenses WHERE uid = ?", (uid,))
    conn.execute("DELETE FROM push_subscriptions WHERE actor = ?", (f"CUST:{uid}",))
    conn.commit()
    conn.close()
    log_activity("MASTER", "캡틴(마스터)", "고객 삭제", f"{uid}")
    return jsonify(ok=True, deleted=uid)



NEWS_QUERY_MAP = {
    "ALL": "나스닥 금값 비트코인 증시",
    "US100": "나스닥 선물 연준",
    "XAUUSD": "국제 금값 시세",
    "US30": "다우존스 미국 증시",
    "WTI": "국제유가 WTI",
    "BTCUSD": "비트코인 시세",
    "EURUSD": "유로 달러 환율",
    "HSI": "항셍지수 홍콩 증시",
}


@app.get("/api/news")
def get_news():
    sym = request.args.get("sym", "ALL")
    q_txt = NEWS_QUERY_MAP.get(sym, NEWS_QUERY_MAP["ALL"])
    items = []
    try:
        url = f"https://news.google.com/rss/search?q={quote(q_txt)}&hl=ko&gl=KR&ceid=KR:ko"
        r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=5)
        r.raise_for_status()
        root = ET.fromstring(r.content)
        for item in root.findall("./channel/item")[:5]:
            title = (item.findtext("title") or "").strip()
            pub_el = item.find("source")
            publisher = pub_el.text.strip() if pub_el is not None and pub_el.text else "경제뉴스"
            if " - " in title:
                title = title.rsplit(" - ", 1)[0].strip()
            desc_raw = item.findtext("description") or ""
            summary = re.sub(r"<[^>]+>", " ", desc_raw)
            summary = re.sub(r"\s+", " ", summary).strip()
            if len(summary) > 120:
                summary = summary[:117] + "..."
            pub_date = item.findtext("pubDate") or ""
            tstr = pub_date[5:16] if len(pub_date) > 16 else ""
            items.append({
                "title": title,
                "publisher": publisher,
                "time": tstr,
                "summary": summary or title,
            })
    except Exception:
        pass
    return jsonify(ok=True, sym=sym, items=items)


def _quote_payload(sym="US100", tf="5m"):
    """실시간 MTR/Yahoo 시세·캔들·지표 페이로드 계산 (읽기 전용 · DB 무접촉).
    인증은 호출부(/api/quote, /api/preview/quote)에서 처리한다. 실패 시 예외를 그대로 올린다."""
    yf_sym = SYMBOL_MAP.get(sym, "NQ=F")
    interval, rng = INTERVAL_MAP.get(tf, ("5m", "1d"))
    dec = 5 if sym == "EURUSD" else 2

    def fetch_mtr():
        token = os.environ.get("MTR_TRADER_API_TOKEN", "").strip()
        if not token:
            return None
        # 2026-12-30: MTR 미지원(항셍 HSI · 일봉 1d)은 MTR 호출 없이 바로 Yahoo 폴백
        if sym not in MTR_SUPPORTED_SYMBOLS or tf not in MTR_INTERVAL_MAP:
            return None
        mtr_tf = MTR_INTERVAL_MAP.get(tf, ("M5", 86400 * 1000 * 3))[0]
        bar_ms = MTR_BAR_MS.get(tf, 300 * 1000)
        chunk_ms = MTR_CHUNK_BARS * bar_ms  # 90캔들 = 1m 90분 · 5m 7.5시간 · 15m 22.5시간 · 60m 90시간
        max_lookback_ms = MTR_MAX_LOOKBACK_MS.get(tf, 12 * 86400 * 1000)
        headers = {"Authorization": f"Bearer {token}"}
        now_ts = datetime.now(timezone.utc).timestamp()
        ckey = f"{sym}:{tf}"
        target_count = 450
        now_ms = int(now_ts * 1000)
        # MTR은 토큰 버킷(엔드포인트당 순간 ~15회, 이후 약 3초에 1회 충전)으로 429를 준다.
        # gunicorn 단일 워커(30초 worker timeout)가 막히지 않도록 한 요청의 MTR 조회 시간을 예산(9초) 안으로 제한한다.
        deadline = time.monotonic() + 9.0

        def _time_left():
            return deadline - time.monotonic()

        cached_c = MTR_CANDLE_CACHE.get(ckey)
        cached_rows = dict(cached_c.get("rows") or {}) if cached_c else {}
        cached_count = len(cached_c.get("candles") or []) if cached_c else 0
        complete = bool(cached_rows) and cached_count >= target_count

        def _to_map(rows):
            out = {}
            for row in rows or []:
                ts = row.get("timestamp")
                if ts is None:
                    continue
                try:
                    out[int(ts)] = (
                        float(row["open"]), float(row["close"]),
                        float(row["high"]), float(row["low"]),
                    )
                except (KeyError, TypeError, ValueError):
                    continue
            return out

        def _get_candles(chunk_from, chunk_to, backoff_retry):
            # 1청크 조회. backoff_retry=True면 429에 한해 1.2s → 2.5s 백오프로 최대 2회 재시도(시간 예산 안에서만).
            # 성공 시 {ts: (o,c,h,l)} (빈 dict 가능), 429·오류·예산 초과로 실패하면 None.
            url = (
                f"https://trader-api.match-trader.com/v1/candles?symbol={sym}&interval={mtr_tf}"
                f"&from={chunk_from}&to={chunk_to}"
            )
            for backoff in ((None, 1.2, 2.5) if backoff_retry else (None,)):
                if backoff is not None:
                    if _time_left() <= backoff + 0.5:
                        return None
                    time.sleep(backoff)
                try:
                    r = requests.get(url, headers=headers, timeout=5)
                except requests.RequestException:
                    return None
                if r.status_code == 200:
                    try:
                        return _to_map(r.json().get("candles", []))
                    except ValueError:
                        return None
                if r.status_code != 429:
                    return None
            return None

        def _save_cache(rows_map, extra=None):
            nonlocal candles
            ts_sorted = sorted(rows_map)[-target_count:]
            new_rows = {ts: rows_map[ts] for ts in ts_sorted}
            candles = [new_rows[ts] for ts in ts_sorted]
            entry = {"ts": now_ts, "candles": candles, "rows": new_rows}
            if extra:
                entry.update(extra)
            MTR_CANDLE_CACHE[ckey] = entry
            return len(ts_sorted)

        candles = None
        do_backfill = not complete
        if complete:
            if now_ts - cached_c["ts"] < 30:
                candles = cached_c["candles"]
            else:
                # 1) 증분 갱신: 이미 450개 캐시가 있으면 과거 백필 없이 최신 구간만 받아 timestamp 기준으로 병합한다.
                #    MTR은 from 쪽부터 최대 100개만 주므로, 창을 90캔들(chunk_ms)로 잡아야 진짜 최신 캔들이 100개 상한 안에 들어온다.
                #    429/오류면 재시도로 워커를 붙잡지 않고 기존 450개 캐시를 그대로 유지한다.
                last_ts = max(cached_rows)
                merged = dict(cached_rows)
                inc_ok = True
                fresh_backfill = False
                if now_ms - last_ts <= chunk_ms:
                    # 평소 증분: 최신 chunk_ms 구간 1회 조회 (캐시의 마지막 캔들과 겹쳐 구멍 없이 이어진다)
                    inc_map = _get_candles(now_ms - chunk_ms, now_ms, backoff_retry=False)
                    if inc_map is None:
                        inc_ok = False
                    elif inc_map:
                        merged.update(inc_map)  # 같은 timestamp(진행 중 캔들 포함)는 최신 응답으로 대체
                else:
                    # 캐시가 한 청크보다 오래됐다(주말·휴장·장기 미접속): 마지막 캔들 다음부터 순방향으로 90캔들씩 따라잡는다.
                    cursor = last_ts - bar_ms
                    budget_out = False
                    for step in range(10):
                        if cursor > now_ms:
                            break
                        if step > 0:
                            if _time_left() <= 0.25 + 0.5:
                                budget_out = True  # 시간 예산 초과 → 받은 데까지 병합해 두고 다음 요청에서 이어서 따라잡는다
                                break
                            time.sleep(0.25)
                        win_to = min(cursor + chunk_ms, now_ms)
                        part = _get_candles(cursor, win_to, backoff_retry=False)
                        if part is None:
                            inc_ok = False  # 429/오류: 기존 캐시 유지
                            break
                        if part:
                            merged.update(part)
                        cursor = win_to + 1
                    if inc_ok and not budget_out and cursor <= now_ms:
                        fresh_backfill = True  # 10스텝으로도 따라잡기 미완료 → 오래된 캐시는 버리고 지금부터 새로 450개 백필
                if fresh_backfill:
                    do_backfill = True
                    MTR_CANDLE_CACHE.pop(ckey, None)  # 오래된 캐시가 빈 백필 결과 대신 반환되지 않게 제거
                    cached_c = None
                    cached_rows = {}
                    cached_count = 0
                else:
                    ts_sorted = sorted(merged)[-target_count:]
                    if not inc_ok or len(ts_sorted) < cached_count:
                        # 429·오류·부분 응답: 기존 캐시를 더 적은 개수로 덮어쓰지 않는다 (30초 쿨다운만 갱신)
                        candles = cached_c["candles"]
                        MTR_CANDLE_CACHE[ckey] = {"ts": now_ts, "candles": candles, "rows": cached_rows}
                    else:
                        _save_cache(merged)

        if do_backfill:
            # 2) 초기 백필: 캐시가 없거나 450개 미만일 때만 과거 방향으로 채운다.
            #    첫 요청이 워커 타임아웃을 넘기지 않도록 요청당 시간 예산·최대 10스텝으로 끊고,
            #    진행 상황(rows·bf_to 커서·bf_ts)을 캐시에 남겨 다음 요청이 이어서 450개까지 채운다.
            #    청크 폭이 90캔들(MTR 100개 상한 이하)이라 100개 경계마다 시간 구멍이 생기지 않는다.
            bf_to = cached_c.get("bf_to") if cached_c else None
            bf_ts = cached_c.get("bf_ts", 0) if cached_c else 0
            can_try = (cached_c is None) or (now_ts - bf_ts >= 5.0)
            if bf_to is not None and now_ms - bf_to > max_lookback_ms:
                can_try = False  # 이보다 더 과거는 찾지 않는다
            if can_try:
                if bf_to is None:
                    bf_to = now_ms
                all_map = dict(cached_rows)
                bf_ts = now_ts
                gap_probe = 1  # 휴장 빈 구간을 만나면 청크 창을 2배씩 넓혀 적은 호출로 건너뛴다 (최대 16배)
                for step in range(10):
                    if len(all_map) >= target_count or _time_left() <= 1.0:
                        break
                    if step > 0:
                        if _time_left() <= 0.25 + 0.5:
                            break
                        time.sleep(0.25)  # 백필 스텝 간 대기
                    probe_ms = min(MTR_CHUNK_BARS * gap_probe * bar_ms, max_lookback_ms)
                    chunk_from = bf_to - probe_ms
                    chunk_map = _get_candles(chunk_from, bf_to, backoff_retry=True)
                    if chunk_map is None:
                        break  # 429/오류 → 진행 상황만 저장하고 다음 요청에서 이어간다
                    if not chunk_map:
                        # 주말·연휴(성탄절 등) 휴장 빈 구간을 만나도 멈추지 않고 이전 구간으로 계속 탐색
                        bf_to = chunk_from - 1
                        gap_probe = min(gap_probe * 2, 16)
                        continue
                    if gap_probe > 1 and len(chunk_map) >= MTR_CANDLE_CAP:
                        # 넓힌 창이 100개 상한에 잘렸다 → 이 응답은 버리고 창을 절반으로 줄여 다시 확인 (건너뛰기 금지)
                        gap_probe = max(1, gap_probe // 2)
                        continue
                    all_map.update(chunk_map)
                    # 받은 캔들 중 가장 오래된 캔들 바로 앞(과거)부터 이어서 채운다 → 1캔들도 건너뛰지 않고, 커서는 반드시 줄어든다
                    bf_to = min(bf_to - 1, min(chunk_map) - 1)
                    gap_probe = 1
                ts_sorted = sorted(all_map)[-target_count:]
                if ts_sorted and len(ts_sorted) >= cached_count:
                    # 진행 상황 저장. 기존 캐시보다 적어지면 절대 덮어쓰지 않는다.
                    if len(ts_sorted) >= target_count:
                        _save_cache(all_map)
                    else:
                        _save_cache(all_map, {"bf_to": bf_to, "bf_ts": bf_ts})
            entry = MTR_CANDLE_CACHE.get(ckey)
            if entry and len(entry.get("candles") or []) >= target_count:
                candles = entry["candles"]
            else:
                # 450개가 아직 안 모인 부분 캔들로는 차트(SMA120/240·BB60)를 그리지 않는다 → Yahoo 폴백
                return None

        qcache = MTR_QUOTE_CACHE.get(sym)
        if qcache and (now_ts - qcache["ts"] < 4):
            p = qcache["price"]
        else:
            p = candles[-1][1]
            qr = requests.get(f"https://trader-api.match-trader.com/v1/quotes?symbol={sym}", headers=headers, timeout=5)
            if qr.status_code == 200:
                qs = qr.json().get("quotes", [])
                if qs and qs[0].get("bid") is not None:
                    p = float(qs[0]["bid"])
            MTR_QUOTE_CACHE[sym] = {"ts": now_ts, "price": p}
        pc = candles[-2][1] if len(candles) >= 2 else p
        cp = round(((p - pc) / pc) * 100, 2) if pc else 0.0
        return candles, p, cp

    try:
        mtr_res = fetch_mtr()
        if mtr_res:
            raw_candles, price, chg_pct = mtr_res
        else:
            url = f"https://query1.finance.yahoo.com/v8/finance/chart/{yf_sym}?interval={interval}&range={rng}"
            resp = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
            resp.raise_for_status()
            data = resp.json()["chart"]["result"][0]
            meta = data["meta"]
            price = float(meta["regularMarketPrice"])
            # Yahoo 5d 범위의 chartPreviousClose는 '5일 전 종가'라 등락률이 틀어짐 → 전일 종가(previousClose) 우선
            prev_close = float(meta.get("previousClose") or meta.get("chartPreviousClose") or price)
            chg_pct = round(((price - prev_close) / prev_close) * 100, 2) if prev_close else 0.0

            q = data["indicators"]["quote"][0]
            raw_candles = []
            for o, c, h, l in zip(q.get("open", []), q.get("close", []), q.get("high", []), q.get("low", [])):
                if None not in (o, c, h, l):
                    raw_candles.append((float(o), float(c), float(h), float(l)))
            # 일붕(1d)은 2y 범위의 chartPreviousClose가 '2년 전 종가'라 등'락률이 틀어짐 → 직전 일봉 종가 대비로 계산
            if tf == "1d" and len(raw_candles) >= 2:
                prev_day = raw_candles[-2][1]
                chg_pct = round(((price - prev_day) / prev_day) * 100, 2) if prev_day else 0.0
        raw_candles = raw_candles[-450:]
        if not raw_candles:
            raise ValueError("no candles")

        closes_all = [c[1] for c in raw_candles]

        def calc_ema(vals, period):
            k = 2.0 / (period + 1)
            out = []
            prev = vals[0]
            for v in vals:
                prev = v * k + prev * (1 - k)
                out.append(prev)
            return out

        def calc_sma_bb(vals, period, mult):
            sma, up, lo = [], [], []
            for i in range(len(vals)):
                w = vals[max(0, i - period + 1): i + 1]
                m = sum(w) / len(w)
                var = sum((x - m) ** 2 for x in w) / len(w)
                sd = var ** 0.5
                sma.append(round(m, dec))
                up.append(round(m + mult * sd, dec))
                lo.append(round(m - mult * sd, dec))
            return sma, up, lo

        ma60, bb_up, bb_lo = calc_sma_bb(closes_all, 60, 0.5)
        ma120, _, _ = calc_sma_bb(closes_all, 120, 0.5)
        ema12 = calc_ema(closes_all, 12)
        ema26 = calc_ema(closes_all, 26)
        macd_line = [a - b for a, b in zip(ema12, ema26)]
        macd_sig = calc_ema(macd_line, 9)
        macd_hist = [round(a - b, dec) for a, b in zip(macd_line, macd_sig)]

        show_n = 200
        vis_candles = raw_candles[-show_n:]
        trs = [h - l for (_, _, h, l) in vis_candles[-12:]]
        atr = sum(trs) / len(trs) if trs else max(price * 0.001, 0.01)
        recent_low = min(c[3] for c in vis_candles[-10:])
        entry = round((recent_low + price) / 2, dec)
        sl_dist = max(round(atr * 1.35, dec), round(price - recent_low, dec) * 0.65)
        sl = round(entry - sl_dist, dec)
        tp = round(entry + sl_dist * 2.0, dec)

        ema9 = [round(x, dec) for x in calc_ema(closes_all, 9)[-show_n:]]

        return {
            "ok": True, "live": True, "sym": sym, "yf_sym": yf_sym, "tf": tf, "dec": dec,
            "price": round(price, dec), "chg_pct": chg_pct, "entry": entry, "tp": tp, "sl": sl, "atr": round(atr, dec),
            "raw_candles": [[round(o, dec), round(c, dec), round(h, dec), round(l, dec)] for (o, c, h, l) in vis_candles],
            "all_closes": [round(x, dec) for x in closes_all],
            "ema": ema9,
            "ma60": ma60[-show_n:],
            "ma120": ma120[-show_n:],
            "bbUp": bb_up[-show_n:],
            "bbLo": bb_lo[-show_n:],
            "macdLine": [round(x, dec) for x in macd_line[-show_n:]],
            "macdSig": [round(x, dec) for x in macd_sig[-show_n:]],
            "macdHist": macd_hist[-show_n:],
        }
    except Exception:
        raise


@app.get("/api/quote")
def quote():
    uid = request.args.get("uid", "").strip()
    staff_id = unquote(request.headers.get("X-Staff-Id", ""))
    passcode = request.headers.get("X-Staff-Pass", "")

    if uid:
        conn = get_db()
        row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
        conn.close()
        if not row:
            return jsonify(ok=False, locked=True, reason="등록되지 않은 고객 코드입니다."), 403
        info = row_to_dict(row)
        if not info["active"]:
            return jsonify(ok=False, locked=True, reason=info["reason"]), 403
    else:
        if not verify_staff_or_master(staff_id, passcode):
            return jsonify(ok=False, locked=True, reason="직원 전용 인증이 필요합니다."), 401

    sym = request.args.get("sym", "US100")
    tf = request.args.get("tf", "5m")
    try:
        return jsonify(**_quote_payload(sym, tf))
    except Exception as e:
        return jsonify(ok=False, error=str(e)), 502


# ===========================================================================
# 회의용 미리보기 전용 읽기 전용 시세 (GET 1개)
# - _preview_guard(): PREVIEW_ENABLED 존중, X-Preview-Token 헤더 또는 ?preview= 토큰 필수(없으면 401)
# - DB·발송·수정 없음. 기존 /api/quote 의 시세 계산 헬퍼(_quote_payload)를 그대로 재사용
# ===========================================================================
@app.get("/api/preview/quote")
def preview_quote():
    denied = _preview_guard()
    if denied:
        return denied
    sym = request.args.get("sym", "US100")
    tf = request.args.get("tf", "5m")
    if sym not in SYMBOL_MAP:
        sym = "US100"
    if tf not in INTERVAL_MAP:
        tf = "5m"
    try:
        return jsonify(**_quote_payload(sym, tf))
    except Exception as e:
        return jsonify(ok=False, error=str(e)), 502


def _resolve_push_actor():
    staff_id = unquote(request.headers.get("X-Staff-Id", "")).strip()
    passcode = unquote(request.headers.get("X-Staff-Pass", "")).strip()
    if passcode == MASTER_PIN and (not staff_id or staff_id == "MASTER"):
        return "MASTER"
    if staff_id and verify_staff_or_master(staff_id, passcode):
        return staff_id
    cust_uid = unquote(request.headers.get("X-Customer-Uid", "")).strip()
    if not cust_uid:
        cust_uid = (request.args.get("uid") or "").strip()
    if not cust_uid and request.is_json:
        cust_uid = ((request.get_json(silent=True) or {}).get("uid") or "").strip()
    if cust_uid:
        conn = get_db()
        row = conn.execute("SELECT * FROM licenses WHERE uid=?", (cust_uid,)).fetchone()
        conn.close()
        if row and row_to_dict(row).get("active"):
            return f"CUST:{cust_uid}"
    return None


def get_vapid_keys():
    conn = get_db()
    priv_row = conn.execute("SELECT v FROM push_settings WHERE k='vapid_priv'").fetchone()
    pub_row = conn.execute("SELECT v FROM push_settings WHERE k='vapid_pub'").fetchone()
    if priv_row and pub_row:
        conn.close()
        return priv_row["v"], pub_row["v"]
    from cryptography.hazmat.primitives.asymmetric import ec
    from cryptography.hazmat.primitives import serialization
    key = ec.generate_private_key(ec.SECP256R1())
    priv_pem = key.private_bytes(
        encoding=serialization.Encoding.PEM,
        format=serialization.PrivateFormat.PKCS8,
        encryption_algorithm=serialization.NoEncryption(),
    ).decode("utf-8")
    pub_raw = key.public_key().public_bytes(
        encoding=serialization.Encoding.X962,
        format=serialization.PublicFormat.UncompressedPoint,
    )
    pub_b64 = base64.urlsafe_b64encode(pub_raw).rstrip(b"=").decode("utf-8")
    conn.execute("INSERT OR REPLACE INTO push_settings (k, v) VALUES ('vapid_priv', ?)", (priv_pem,))
    conn.execute("INSERT OR REPLACE INTO push_settings (k, v) VALUES ('vapid_pub', ?)", (pub_b64,))
    conn.commit()
    conn.close()
    return priv_pem, pub_b64


def send_web_push(sub_json_str, title, body, url="/", tag="gsi-signal"):
    from pywebpush import webpush, WebPushException
    from py_vapid import Vapid
    priv_pem, _ = get_vapid_keys()
    vapid = Vapid.from_pem(priv_pem.encode("utf-8"))
    sub = json.loads(sub_json_str) if isinstance(sub_json_str, str) else sub_json_str
    payload = json.dumps({"title": title, "body": body, "url": url, "tag": tag}, ensure_ascii=False)
    try:
        webpush(
            subscription_info=sub,
            data=payload,
            vapid_private_key=vapid,
            vapid_claims={"sub": "mailto:admin@gsi-prodesk.onrender.com"},
            ttl=300,
        )
        return True, None
    except WebPushException as e:
        code = getattr(getattr(e, "response", None), "status_code", None)
        return False, (code, str(e))
    except Exception as e:
        return False, (None, str(e))


@app.get("/sw.js")
def service_worker():
    resp = send_from_directory(".", "sw.js", mimetype="application/javascript")
    resp.headers["Service-Worker-Allowed"] = "/"
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


@app.get("/api/push/vapid")
def push_vapid():
    actor = _resolve_push_actor()
    if not actor:
        return jsonify(ok=False, error="로그인이 필요합니다."), 403
    _, pub_b64 = get_vapid_keys()
    return jsonify(ok=True, publicKey=pub_b64)


@app.post("/api/push/subscribe")
def push_subscribe():
    actor = _resolve_push_actor()
    if not actor:
        return jsonify(ok=False, error="로그인이 필요합니다."), 403
    data = request.get_json(silent=True) or {}
    sub = data.get("subscription") or {}
    endpoint = (sub.get("endpoint") or "").strip()
    if not endpoint:
        return jsonify(ok=False, error="유효한 구독 정보가 없습니다."), 400
    sym = (data.get("sym") or "US100").strip()
    tf = (data.get("tf") or "5m").strip()
    preset = (data.get("preset") or "jeju04_bb60_macd").strip()
    now_str = datetime.now(KST).strftime("%Y-%m-%d %H:%M")
    conn = get_db()
    conn.execute(
        """
        INSERT INTO push_subscriptions (actor, endpoint, sub_json, sym, tf, preset, enabled, futures_enabled, created_at)
        VALUES (?, ?, ?, ?, ?, ?, 1, 1, ?)
        ON CONFLICT(endpoint) DO UPDATE SET
            actor=excluded.actor,
            sub_json=excluded.sub_json,
            sym=excluded.sym,
            tf=excluded.tf,
            preset=excluded.preset,
            enabled=1,
            futures_enabled=1
        """,
        (actor, endpoint, json.dumps(sub, ensure_ascii=False), sym, tf, preset, now_str),
    )
    conn.commit()
    conn.close()
    return jsonify(ok=True)


@app.post("/api/push/unsubscribe")
def push_unsubscribe():
    """기기 알림 해제. 마스터 기기에서 국내주식/코인 알림이 켜져 있으면
    해외선물 알림(futures_enabled)만 끄고 구독(enabled)은 유지한다.
    (scope='all' 명시 또는 일반 직원·고객은 기존처럼 enabled=0 전체 해제)
    """
    actor = _resolve_push_actor()
    if not actor:
        return jsonify(ok=False, error="권한이 없습니다."), 403
    data = request.get_json(silent=True) or {}
    endpoint = (data.get("endpoint") or "").strip()
    scope = str(data.get("scope") or "").strip().lower()
    conn = get_db()
    futures_only = False
    try:
        if scope == "all":
            if endpoint:
                conn.execute("UPDATE push_subscriptions SET enabled=0, futures_enabled=0 WHERE endpoint=?", (endpoint,))
            else:
                conn.execute("UPDATE push_subscriptions SET enabled=0, futures_enabled=0 WHERE actor=?", (actor,))
        elif endpoint:
            row = conn.execute(
                "SELECT id, actor, COALESCE(kr_enabled,1) AS kr_enabled, COALESCE(coin_enabled,1) AS coin_enabled "
                "FROM push_subscriptions WHERE endpoint=?",
                (endpoint,),
            ).fetchone()
            if row is not None and row["actor"] == "MASTER" and (row["kr_enabled"] == 1 or row["coin_enabled"] == 1):
                # 마스터 국내주식·코인 알림은 계속 발송되도록 구독은 살리고 해외선물만 끔
                conn.execute("UPDATE push_subscriptions SET futures_enabled=0 WHERE id=?", (row["id"],))
                futures_only = True
            elif row is not None:
                conn.execute("UPDATE push_subscriptions SET enabled=0 WHERE id=?", (row["id"],))
        else:
            if actor == "MASTER":
                cur = conn.execute(
                    "UPDATE push_subscriptions SET futures_enabled=0 WHERE actor='MASTER' AND enabled=1 "
                    "AND (COALESCE(kr_enabled,1)=1 OR COALESCE(coin_enabled,1)=1)"
                )
                futures_only = cur.rowcount > 0
                conn.execute(
                    "UPDATE push_subscriptions SET enabled=0 WHERE actor='MASTER' AND enabled=1 "
                    "AND COALESCE(kr_enabled,1)=0 AND COALESCE(coin_enabled,1)=0"
                )
            else:
                conn.execute("UPDATE push_subscriptions SET enabled=0 WHERE actor=?", (actor,))
        conn.commit()
    finally:
        conn.close()
    return jsonify(ok=True, futuresOnly=futures_only, keptSubscription=futures_only)


@app.post("/api/push/test")
def push_test():
    actor = _resolve_push_actor()
    if not actor:
        return jsonify(ok=False, error="로그인이 필요합니다."), 403
    data = request.get_json(silent=True) or {}
    endpoint = (data.get("endpoint") or "").strip()
    conn = get_db()
    if endpoint:
        rows = conn.execute("SELECT * FROM push_subscriptions WHERE endpoint=? AND enabled=1", (endpoint,)).fetchall()
    else:
        rows = conn.execute("SELECT * FROM push_subscriptions WHERE actor=? AND enabled=1", (actor,)).fetchall()
    conn.close()
    if not rows:
        return jsonify(ok=False, error="먼저 '알림 켜기'를 눌러 기기를 등록해 주세요."), 400
    sent = 0
    last_err = ""
    for r in rows:
        tf_label = "전체 봉(1·5·15·60분·일봉)" if r["tf"] == "ALL" else r["tf"]
        target_url = f"/?uid={r['actor'][5:]}" if (r["actor"] or "").startswith("CUST:") else "/"
        ok, err = send_web_push(
            r["sub_json"],
            "🔔 GSI Pro-Desk 테스트 알림",
            f"[{r['sym']} · {tf_label}] 백그라운드·잠금화면 푸시 알림이 정상 작동 중입니다!",
            url=target_url,
            tag="gsi-test",
        )
        if ok:
            sent += 1
        else:
            if err:
                last_err = str(err[1])
            if err and err[0] in (404, 410):
                c2 = get_db()
                c2.execute("DELETE FROM push_subscriptions WHERE id=?", (r["id"],))
                c2.commit()
                c2.close()
    if sent == 0:
        return jsonify(ok=False, error=last_err or "전송에 실패했습니다."), 502
    return jsonify(ok=True, sent=sent)


# ============================================================================
# 고객 타점 알림 설정 (2026-12-30)
# - 제주04 전용(+ 마스터) · ALLOWED_SUB_MANAGERS 화이트리스트 (다른 직원은 403)
# - 대상: 본인(제주04 · actor='제주04') 또는 제주04 담당 고객(CUST:<uid>)
# - 지표: jeju04_bb60_macd 고정 · 종목 US100/XAUUSD/HSI/BTCUSD · 봉 1m/5m/15m/60m/1d
# - 저장된 타깃은 push_watch_targets 에 actor 단위로 쌓이고, _push_watcher_loop 가
#   actor 의 활성 웹푸시 기기(sub_json)로 발송한다. (기존 push_subscriptions 미변경·미삭제)
# ============================================================================
ALLOWED_SUB_MANAGERS = {"제주04"}
SUB_MANAGER_PRESET = "jeju04_bb60_macd"
SUB_MANAGER_SYMBOLS = ("US100", "XAUUSD", "HSI", "BTCUSD")
SUB_MANAGER_SYM_LABELS = {"US100": "나스닥", "XAUUSD": "골드", "HSI": "항셍", "BTCUSD": "비트코인"}
SUB_MANAGER_TFS = ("1m", "5m", "15m", "60m", "1d")
SUB_MANAGER_TF_LABELS = {"1m": "1분봉", "5m": "5분봉", "15m": "15분봉", "60m": "60분봉", "1d": "일봉"}


def _sub_manager_auth():
    """고객 타점 알림 설정 권한 — 마스터 또는 ALLOWED_SUB_MANAGERS(제주04)만 통과."""
    pin = request.headers.get("X-Master-Pin", "")
    if pin and pin == MASTER_PIN:
        return {"role": "master", "staffId": "MASTER", "staffName": "캡틴(마스터)"}, None
    staff_id = unquote(request.headers.get("X-Staff-Id", "")).strip()
    passcode = unquote(request.headers.get("X-Staff-Pass", "")).strip()
    auth = verify_staff_or_master(staff_id, passcode)
    if not auth:
        return None, (jsonify(ok=False, error="직원 인증이 필요합니다."), 401)
    if auth["role"] == "staff" and auth["staffId"] not in ALLOWED_SUB_MANAGERS:
        return None, (jsonify(ok=False, error="고객 타점 알림 설정 권한이 없습니다. (제주04 전용)"), 403)
    return auth, None


def _sub_manager_resolve_target(auth, target):
    """대상 문자열 → (actor, label, error_response).
    'self'/'me' = 제주04 본인 · '제주04' = 제주04(마스터만) · 그 외는 고객 uid (CUST: 접두 허용)."""
    t = str(target or "").strip()
    if t.startswith("CUST:"):
        t = t[5:]
    if t in ("self", "me"):
        if auth["role"] == "master":
            return None, "", (jsonify(ok=False, error="대상을 선택해 주세요. (고객 uid 또는 제주04)"), 400)
        return auth["staffId"], "내 알림", None
    if t == "제주04":
        if auth["role"] == "master" or auth["staffId"] == "제주04":
            return "제주04", "제주04 (직원)", None
        return None, "", (jsonify(ok=False, error="접근 권한이 없습니다."), 403)
    if not t:
        return None, "", (jsonify(ok=False, error="대상(고객 uid 또는 self)이 필요합니다."), 400)
    conn = get_db()
    row = conn.execute("SELECT uid, display_name, created_by FROM licenses WHERE uid = ?", (t,)).fetchone()
    if row is None:
        staff_row = conn.execute("SELECT staff_id FROM staff_accounts WHERE staff_id = ?", (t,)).fetchone()
        conn.close()
        if staff_row is not None:
            # 다른 직원 계정은 절대 설정 불가
            return None, "", (jsonify(ok=False, error="다른 직원의 알림 설정은 변경할 수 없습니다."), 403)
        return None, "", (jsonify(ok=False, error="등록되지 않은 고객 코드입니다."), 404)
    conn.close()
    owner = row["created_by"] or "MASTER"
    if auth["role"] == "staff" and owner != auth["staffId"]:
        return None, "", (jsonify(ok=False, error="본인 담당 고객만 설정할 수 있습니다."), 403)
    label = (row["display_name"] or "").strip() or row["uid"]
    return f"CUST:{row['uid']}", label, None


def _sub_manager_state(actor, target_label=""):
    """특정 actor의 타점 설정 상태(타깃·기기 수·텔레그램 연결) — endpoint/sub_json 등 민감값은 미포함."""
    conn = get_db()
    try:
        trows = conn.execute(
            "SELECT * FROM push_watch_targets WHERE actor=? AND enabled=1 ORDER BY id", (actor,)
        ).fetchall()
        dev_rows = conn.execute(
            "SELECT id, sym, tf, preset, created_at FROM push_subscriptions "
            "WHERE actor=? AND enabled=1 AND COALESCE(futures_enabled,1)=1 ORDER BY id", (actor,)
        ).fetchall()
        label = target_label
        if actor.startswith("CUST:"):
            uid = actor[5:]
            link = conn.execute(
                "SELECT active, tg_username, linked_at FROM customer_telegram_links WHERE uid=?", (uid,)
            ).fetchone()
            if link is not None:
                tg = {"linked": True, "active": bool(link["active"]), "username": link["tg_username"] or ""}
            else:
                tg = {"linked": False, "active": False, "username": ""}
            if not label:
                lic = conn.execute("SELECT display_name FROM licenses WHERE uid=?", (uid,)).fetchone()
                label = ((lic["display_name"] or "").strip() if lic is not None else "") or uid
        else:
            chat = _events_staff_chat(actor)
            tg = {"linked": bool(chat), "active": bool(chat), "username": ""}
    finally:
        conn.close()
    targets = [{
        "id": t["id"], "sym": t["sym"], "symName": SUB_MANAGER_SYM_LABELS.get(t["sym"], t["sym"]),
        "tf": t["tf"], "tfName": SUB_MANAGER_TF_LABELS.get(t["tf"], t["tf"]),
        "preset": t["preset"], "updatedAt": t["updated_at"] or "",
    } for t in trows]
    return {
        "ok": True, "actor": actor, "label": label or actor, "preset": SUB_MANAGER_PRESET,
        "targets": targets,
        "devices": {"count": len(dev_rows), "items": [
            {"sym": d["sym"], "tf": d["tf"], "preset": d["preset"], "createdAt": d["created_at"]} for d in dev_rows
        ]},
        "telegram": tg,
    }


@app.get("/api/sub-manager/targets")
def sub_manager_targets_get():
    auth, denied = _sub_manager_auth()
    if denied:
        return denied
    actor, label, err = _sub_manager_resolve_target(auth, request.args.get("target", ""))
    if err:
        return err
    return jsonify(**_sub_manager_state(actor, label))


@app.post("/api/sub-manager/targets/save")
def sub_manager_targets_save():
    auth, denied = _sub_manager_auth()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    actor, label, err = _sub_manager_resolve_target(auth, data.get("target"))
    if err:
        return err
    tf = str(data.get("tf") or "").strip()
    if tf not in SUB_MANAGER_TFS:
        return jsonify(ok=False, error="봉은 1분·5분·15분·60분·일봉 중에서 선택해 주세요."), 400
    preset = str(data.get("preset") or SUB_MANAGER_PRESET).strip()
    if preset != SUB_MANAGER_PRESET:
        return jsonify(ok=False, error="고객 타점 알림은 BB60+MACD(jeju04_bb60_macd) 지표만 설정할 수 있습니다."), 400
    raw_syms = data.get("syms") or []
    if isinstance(raw_syms, str):
        raw_syms = [x.strip() for x in raw_syms.split(",") if x.strip()]
    syms = []
    for s in raw_syms:
        s = str(s).strip().upper()
        if s not in SUB_MANAGER_SYMBOLS:
            return jsonify(ok=False, error="종목은 나스닥·골드·항셍·비트코인 중에서 선택해 주세요."), 400
        if s not in syms:
            syms.append(s)
    if not syms:
        return jsonify(ok=False, error="알림 받을 종목을 하나 이상 선택해 주세요."), 400
    now_str = datetime.now(KST).strftime("%Y-%m-%d %H:%M")
    conn = get_db()
    try:
        existing = conn.execute(
            "SELECT id, sym, tf, enabled FROM push_watch_targets WHERE actor=? AND preset=?",
            (actor, SUB_MANAGER_PRESET),
        ).fetchall()
        want = {(s, tf) for s in syms}
        have = set()
        for row in existing:
            if (row["sym"], row["tf"]) in want:
                have.add((row["sym"], row["tf"]))
                if not row["enabled"]:
                    conn.execute(
                        "UPDATE push_watch_targets SET enabled=1, last_sig='', created_by=?, updated_at=? WHERE id=?",
                        (auth["staffId"], now_str, row["id"]),
                    )
            elif row["enabled"]:
                # 새 선택에 없는 기존 설정은 지우지 않고 해제만(추가/변경 되돌림 여지 보존)
                conn.execute("UPDATE push_watch_targets SET enabled=0, updated_at=? WHERE id=?", (now_str, row["id"]))
        for (s, tf_v) in want - have:
            conn.execute(
                "INSERT INTO push_watch_targets (actor, sym, tf, preset, enabled, last_sig, created_by, created_at, updated_at) "
                "VALUES (?, ?, ?, ?, 1, '', ?, ?, ?)",
                (actor, s, tf_v, SUB_MANAGER_PRESET, auth["staffId"], now_str, now_str),
            )
        conn.commit()
    finally:
        conn.close()
    log_activity(auth["staffId"], auth["staffName"], "타점 알림 설정", f"{label or actor} · {', '.join(syms)} · {tf}")
    return jsonify(**_sub_manager_state(actor, label))


@app.post("/api/sub-manager/targets/delete")
def sub_manager_targets_delete():
    auth, denied = _sub_manager_auth()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    actor, label, err = _sub_manager_resolve_target(auth, data.get("target"))
    if err:
        return err
    raw_syms = data.get("syms") or []
    if isinstance(raw_syms, str):
        raw_syms = [x.strip() for x in raw_syms.split(",") if x.strip()]
    syms = [str(s).strip().upper() for s in raw_syms if str(s).strip()]
    tf = str(data.get("tf") or "").strip()
    conn = get_db()
    try:
        if syms:
            q = "DELETE FROM push_watch_targets WHERE actor=? AND preset=? AND sym IN (%s)" % ",".join("?" * len(syms))
            params = [actor, SUB_MANAGER_PRESET] + syms
            if tf:
                q += " AND tf=?"
                params.append(tf)
            conn.execute(q, params)
        else:
            conn.execute("DELETE FROM push_watch_targets WHERE actor=? AND preset=?", (actor, SUB_MANAGER_PRESET))
        conn.commit()
    finally:
        conn.close()
    log_activity(auth["staffId"], auth["staffName"], "타점 알림 해제", f"{label or actor}" + (f" · {', '.join(syms)}" if syms else " · 전체"))
    return jsonify(**_sub_manager_state(actor, label))


@app.get("/api/sub-manager/overview")
def sub_manager_overview():
    """마스터 전용 점검용: 전체 웹푸시 구독 현황(민감값 제외) + 관리 타깃 목록."""
    auth, denied = _sub_manager_auth()
    if denied:
        return denied
    if auth["role"] != "master":
        return jsonify(ok=False, error="마스터 전용입니다."), 403
    conn = get_db()
    try:
        subs = conn.execute(
            "SELECT actor, sym, tf, preset, enabled, COALESCE(futures_enabled,1) AS futures_enabled, created_at FROM push_subscriptions ORDER BY actor, id"
        ).fetchall()
        targets = conn.execute(
            "SELECT actor, sym, tf, preset, enabled, created_by, created_at, updated_at FROM push_watch_targets ORDER BY actor, id"
        ).fetchall()
        links = conn.execute("SELECT uid, active FROM customer_telegram_links ORDER BY uid").fetchall()
    finally:
        conn.close()
    return jsonify(
        ok=True,
        subscriptions=[{
            "actor": s["actor"], "sym": s["sym"], "tf": s["tf"], "preset": s["preset"],
            "enabled": bool(s["enabled"]), "futuresEnabled": bool(s["futures_enabled"]), "createdAt": s["created_at"],
        } for s in subs],
        targets=[{
            "actor": t["actor"], "sym": t["sym"], "tf": t["tf"], "preset": t["preset"],
            "enabled": bool(t["enabled"]), "createdBy": t["created_by"], "updatedAt": t["updated_at"],
        } for t in targets],
        telegramLinks=[{"uid": l["uid"], "active": bool(l["active"])} for l in links],
    )


def _py_ema(vals, period):
    if not vals:
        return []
    k = 2.0 / (period + 1)
    out = [vals[0]]
    for v in vals[1:]:
        out.append(v * k + out[-1] * (1.0 - k))
    return out


def _py_sma(vals, period):
    out = []
    s = 0.0
    for i, v in enumerate(vals):
        s += v
        if i >= period:
            s -= vals[i - period]
        cnt = period if i >= period - 1 else (i + 1)
        out.append(s / cnt)
    return out


def _py_bb(vals, period, mult):
    up, lo = [], []
    for i in range(len(vals)):
        w = vals[max(0, i - period + 1):i + 1]
        m = sum(w) / len(w)
        var = sum((x - m) ** 2 for x in w) / len(w)
        sd = var ** 0.5
        up.append(m + mult * sd)
        lo.append(m - mult * sd)
    return up, lo


def _py_rsi(vals, period=14):
    if len(vals) < period + 1:
        return [50.0] * len(vals)
    rsis = [50.0] * len(vals)
    gains, losses = [], []
    for i in range(1, len(vals)):
        diff = vals[i] - vals[i - 1]
        gains.append(max(diff, 0.0))
        losses.append(max(-diff, 0.0))
    avg_g = sum(gains[:period]) / period
    avg_l = sum(losses[:period]) / period
    rsis[period] = 100.0 if avg_l == 0 else 100.0 - (100.0 / (1.0 + avg_g / avg_l))
    for i in range(period, len(gains)):
        avg_g = (avg_g * (period - 1) + gains[i]) / period
        avg_l = (avg_l * (period - 1) + losses[i]) / period
        rsis[i + 1] = 100.0 if avg_l == 0 else 100.0 - (100.0 / (1.0 + avg_g / avg_l))
    return rsis


def _calc_jeju04_v18_signals(candles):
    n = len(candles)
    if n < 65:
        return [None] * n
    closes = [float(c[1]) for c in candles]
    bb_up, bb_lo = _py_bb(closes, 60, 0.5)
    sma120 = _py_sma(closes, 120)
    sma240 = _py_sma(closes, 240)
    ema12 = _py_ema(closes, 12)
    ema26 = _py_ema(closes, 26)
    macd_line = [ema12[i] - ema26[i] for i in range(n)]
    signal_line = _py_ema(macd_line, 9)

    signals = [None] * n
    long_bb_bar = short_bb_bar = None
    long_macd_bar = short_macd_bar = None
    long_macd_consumed = short_macd_consumed = False
    prev_long_near = prev_short_near = False
    pos = 0
    take_profit = 0.0
    max_band_dist = 100.0

    for i in range(2, n):
        close = closes[i]
        prev_close = closes[i - 1]
        high = float(candles[i][2])
        low = float(candles[i][3])
        up, lo = bb_up[i], bb_lo[i]
        prev_up, prev_lo = bb_up[i - 1], bb_lo[i - 1]

        sig = signal_line[i]
        prev_sig = signal_line[i - 1]
        sig_slope = sig - prev_sig
        sig_rising = sig > prev_sig and prev_sig > signal_line[i - 2]
        sig_falling = sig < prev_sig and prev_sig < signal_line[i - 2]
        long_eta = (-sig / sig_slope) if (sig_slope > 0 and sig < 0) else None
        short_eta = (-sig / sig_slope) if (sig_slope < 0 and sig > 0) else None
        long_near = (sig < 0 and sig_rising and long_eta is not None and long_eta <= 2.0)
        short_near = (sig > 0 and sig_falling and short_eta is not None and short_eta <= 2.0)
        long_cross = prev_sig <= 0 and sig > 0
        short_cross = prev_sig >= 0 and sig < 0
        long_event = (long_near and not prev_long_near) or long_cross
        short_event = (short_near and not prev_short_near) or short_cross
        prev_long_near = long_near
        prev_short_near = short_near

        if sig < 0 and not long_near:
            long_macd_consumed = False
        if sig > 0 and not short_near:
            short_macd_consumed = False

        long_raw = prev_close <= prev_up and close > up
        short_raw = prev_close >= prev_lo and close < lo
        long_dist = close - up
        short_dist = lo - close
        long_dist_ok = 0 < long_dist < max_band_dist
        short_dist_ok = 0 < short_dist < max_band_dist

        if long_raw:
            short_bb_bar = short_macd_bar = None
        if short_raw:
            long_bb_bar = long_macd_bar = None
        if long_raw and not long_dist_ok:
            long_bb_bar = None
        if short_raw and not short_dist_ok:
            short_bb_bar = None
        if long_raw and long_dist_ok:
            long_bb_bar = i
        if short_raw and short_dist_ok:
            short_bb_bar = i

        if long_event and not long_macd_consumed and not short_raw:
            long_macd_bar = i
            short_macd_bar = None
        if short_event and not short_macd_consumed and not long_raw:
            short_macd_bar = i
            long_macd_bar = None

        if long_bb_bar is not None and i - long_bb_bar > 5:
            long_bb_bar = None
        if short_bb_bar is not None and i - short_bb_bar > 5:
            short_bb_bar = None
        if long_macd_bar is not None and i - long_macd_bar > 3:
            long_macd_bar = None
        if short_macd_bar is not None and i - short_macd_bar > 3:
            short_macd_bar = None
        if short_cross:
            long_macd_bar = None
        if long_cross:
            short_macd_bar = None

        long_pair = (
            long_bb_bar is not None and long_macd_bar is not None and i == max(long_bb_bar, long_macd_bar)
            and ((long_macd_bar - long_bb_bar <= 5) if long_bb_bar <= long_macd_bar else (long_bb_bar - long_macd_bar <= 3))
        )
        short_pair = (
            short_bb_bar is not None and short_macd_bar is not None and i == max(short_bb_bar, short_macd_bar)
            and ((short_macd_bar - short_bb_bar <= 5) if short_bb_bar <= short_macd_bar else (short_bb_bar - short_macd_bar <= 3))
        )

        long_sig = long_pair and close > up and long_dist_ok and sig_slope > 0
        short_sig = short_pair and close < lo and short_dist_ok and sig_slope < 0

        tp_hit = False
        if pos == 1 and high >= take_profit:
            pos = 0
            tp_hit = True
        elif pos == -1 and low <= take_profit:
            pos = 0
            tp_hit = True

        long_stop = (not tp_hit) and pos == 1 and close < lo
        short_stop = (not tp_hit) and pos == -1 and close > up
        switch_long = short_stop and long_sig
        switch_short = long_stop and short_sig

        if long_stop and not switch_short:
            pos = 0
        elif short_stop and not switch_long:
            pos = 0

        long_entry = pos == 0 and (not tp_hit) and long_sig
        short_entry = pos == 0 and (not tp_hit) and short_sig
        ma_ready = i >= 239

        if long_entry or switch_long:
            take_profit = close + (close - lo) * 1.0
            pos = 1
            hidden = ma_ready and close > sma120[i] and close > sma240[i]
            signals[i] = ('HIDDEN_SWITCH_LONG' if hidden else 'SWITCH_LONG') if switch_long else ('HIDDEN_LONG' if hidden else 'LONG')
            long_macd_consumed = True
            long_bb_bar = short_bb_bar = long_macd_bar = short_macd_bar = None
        elif short_entry or switch_short:
            take_profit = close - (up - close) * 1.0
            pos = -1
            hidden = ma_ready and close < sma120[i] and close < sma240[i]
            signals[i] = ('HIDDEN_SWITCH_SHORT' if hidden else 'SWITCH_SHORT') if switch_short else ('HIDDEN_SHORT' if hidden else 'SHORT')
            short_macd_consumed = True
            long_bb_bar = short_bb_bar = long_macd_bar = short_macd_bar = None
    return signals


def _detect_latest_signal(qdata, preset, custom_map=None):
    candles = qdata.get("raw_candles") or []
    if len(candles) < 15:
        return None
    closes = [float(c[1]) for c in candles]
    idx = len(candles) - 2  # last closed candle
    c_prev = closes[idx - 1]
    c_cur = closes[idx]
    price = c_cur
    sym = qdata["sym"]
    tf = qdata["tf"]

    if preset == "jeju04_bb60_macd":
        sigs = _calc_jeju04_v18_signals(candles)
        s = sigs[idx] if idx < len(sigs) else None
        if not s:
            return None
        titles = {
            "LONG": ("📈", "매수(LONG) 타점 도달"),
            "HIDDEN_LONG": ("📈", "히든 매수(H·LONG) 타점 도달"),
            "SWITCH_LONG": ("📈", "스위칭 매수(SW·LONG) 타점 도달"),
            "HIDDEN_SWITCH_LONG": ("📈", "히든 스위칭 매수(H·SW·LONG) 타점 도달"),
            "SHORT": ("📉", "매도(SHORT) 타점 도달"),
            "HIDDEN_SHORT": ("📉", "히든 매도(H·SHORT) 타점 도달"),
            "SWITCH_SHORT": ("📉", "스위칭 매도(SW·SHORT) 타점 도달"),
            "HIDDEN_SWITCH_SHORT": ("📉", "히든 스위칭 매도(H·SW·SHORT) 타점 도달"),
        }
        emo, desc = titles.get(s, ("📊", s))
        sym_label = SYMBOL_LABELS.get(sym, sym)
        return f"{s}:{idx}:{price}", f"{emo} {sym_label} {tf} {desc}", f"참고가 {price} · BB60+MACD Signal"

    if preset == "staff_ma_bb_macd":
        bb_up = qdata.get("bbUp") or []
        bb_lo = qdata.get("bbLo") or []
        macd_l = qdata.get("macdLine") or []
        macd_s = qdata.get("macdSig") or []
        if len(bb_up) <= idx or len(macd_s) <= idx:
            return None
        cross_up = macd_l[idx - 1] <= macd_s[idx - 1] and macd_l[idx] > macd_s[idx]
        cross_dn = macd_l[idx - 1] >= macd_s[idx - 1] and macd_l[idx] < macd_s[idx]
        label = "BB60+MACD" if preset == "jeju04_bb60_macd" else "MA60/120+BB60+MACD"
        if cross_up and c_cur >= bb_lo[idx]:
            return f"LONG:{idx}:{price}", f"📈 {sym} {tf} 매수(LONG) 기준 도달", f"참고가 {price} · {label} 상향 교차"
        if cross_dn and c_cur <= bb_up[idx]:
            return f"SHORT:{idx}:{price}", f"📉 {sym} {tf} 매도(SHORT) 기준 도달", f"참고가 {price} · {label} 하향 교차"
        return None

    if preset == "mtr_ema":
        f_ma = _py_ema(closes, 5)
        s_ma = _py_ema(closes, 20)
        if f_ma[idx - 1] <= s_ma[idx - 1] and f_ma[idx] > s_ma[idx]:
            return f"EMA5_20_L:{idx}:{price}", f"📈 {sym} {tf} EMA 5/20 골든크로스", f"참고가 {price} · 단기(5) > 장기(20) 상향 돌파"
        if f_ma[idx - 1] >= s_ma[idx - 1] and f_ma[idx] < s_ma[idx]:
            return f"EMA5_20_S:{idx}:{price}", f"📉 {sym} {tf} EMA 5/20 데드크로스", f"참고가 {price} · 단기(5) < 장기(20) 하향 돌파"
        return None

    if preset == "scalp":
        up, lo = _py_bb(closes, 20, 2.0)
        if c_prev > lo[idx - 1] and c_cur <= lo[idx]:
            return f"BB20_L:{idx}:{price}", f"📈 {sym} {tf} 볼린저밴드(20,2) 하단 도달", f"참고가 {price} · BB 하단선 터치/이탈"
        if c_prev < up[idx - 1] and c_cur >= up[idx]:
            return f"BB20_S:{idx}:{price}", f"📉 {sym} {tf} 볼린저밴드(20,2) 상단 도달", f"참고가 {price} · BB 상단선 터치/돌파"
        return None

    if custom_map and preset in custom_map:
        p = custom_map[preset]
        pname = p["name"]
        cfg = p["config"]
        ma_type = (cfg.get("maType") or "EMA").upper()
        fast_p = max(2, int(cfg.get("fast") or p["ema_fast"] or 5))
        slow_p = max(3, int(cfg.get("slow") or p["ema_slow"] or 20))
        bb_p = max(5, int(cfg.get("bbPer") or 20))
        b_mult = float(p["band_mult"] or 0.0)
        sub_ind = (cfg.get("sub") or "NONE").upper()

        ma_fn = _py_sma if ma_type == "SMA" else _py_ema
        f_ma = ma_fn(closes, fast_p)
        s_ma = ma_fn(closes, slow_p)
        if f_ma[idx - 1] <= s_ma[idx - 1] and f_ma[idx] > s_ma[idx]:
            return f"C_MA_L:{idx}:{price}", f"📈 [{pname}] {sym} {tf} 골든크로스", f"참고가 {price} · {ma_type} {fast_p}/{slow_p} 상향 교차"
        if f_ma[idx - 1] >= s_ma[idx - 1] and f_ma[idx] < s_ma[idx]:
            return f"C_MA_S:{idx}:{price}", f"📉 [{pname}] {sym} {tf} 데드크로스", f"참고가 {price} · {ma_type} {fast_p}/{slow_p} 하향 교차"

        if b_mult > 0:
            up, lo = _py_bb(closes, bb_p, b_mult)
            if c_prev > lo[idx - 1] and c_cur <= lo[idx]:
                return f"C_BB_L:{idx}:{price}", f"📈 [{pname}] {sym} {tf} BB 하단 도달", f"참고가 {price} · BB({bb_p},{b_mult}) 하단선 도달"
            if c_prev < up[idx - 1] and c_cur >= up[idx]:
                return f"C_BB_S:{idx}:{price}", f"📉 [{pname}] {sym} {tf} BB 상단 도달", f"참고가 {price} · BB({bb_p},{b_mult}) 상단선 도달"

        if sub_ind == "RSI":
            rsi = _py_rsi(closes, 14)
            if rsi[idx - 1] > 30 and rsi[idx] <= 30:
                return f"C_RSI_L:{idx}:{price}", f"📈 [{pname}] {sym} {tf} RSI 과매도(30↓)", f"참고가 {price} · RSI {rsi[idx]:.1f}"
            if rsi[idx - 1] < 70 and rsi[idx] >= 70:
                return f"C_RSI_S:{idx}:{price}", f"📉 [{pname}] {sym} {tf} RSI 과매수(70↑)", f"참고가 {price} · RSI {rsi[idx]:.1f}"
        elif sub_ind == "MACD":
            macd_l = qdata.get("macdLine") or []
            macd_s = qdata.get("macdSig") or []
            if len(macd_s) > idx:
                if macd_l[idx - 1] <= macd_s[idx - 1] and macd_l[idx] > macd_s[idx]:
                    return f"C_MACD_L:{idx}:{price}", f"📈 [{pname}] {sym} {tf} MACD 상향 교차", f"참고가 {price} · MACD 시그널 돌파"
                if macd_l[idx - 1] >= macd_s[idx - 1] and macd_l[idx] < macd_s[idx]:
                    return f"C_MACD_S:{idx}:{price}", f"📉 [{pname}] {sym} {tf} MACD 하향 교차", f"참고가 {price} · MACD 시그널 이탈"
        return None

    ema = qdata.get("ema") or []
    if len(ema) <= idx:
        return None
    if c_prev <= ema[idx - 1] and c_cur > ema[idx]:
        return f"EMA_LONG:{idx}:{price}", f"📈 {sym} {tf} 상향 돌파", f"참고가 {price} · EMA9 기준선 상향 돌파"
    if c_prev >= ema[idx - 1] and c_cur < ema[idx]:
        return f"EMA_SHORT:{idx}:{price}", f"📉 {sym} {tf} 하향 돌파", f"참고가 {price} · EMA9 기준선 하향 돌파"
    return None


# 해외선물 타점 푸시 대상: enabled=1 이고 기기별 해외선물 알림(futures_enabled)이 켜진 구독만
FUTURES_PUSH_SUBS_SQL = "SELECT * FROM push_subscriptions WHERE enabled=1 AND COALESCE(futures_enabled,1)=1"


def _push_watcher_loop():
    time.sleep(15)
    port = int(os.environ.get("PORT", 8080))
    # 2026-12-30: 일봉(1d) 포함 — 기존 ALL 구독자 과부하 방지를 위해 1d 시세는 180초에 1번만 갱신
    all_tfs = ["1m", "5m", "15m", "60m", "1d"]
    daily_quote_cache = {}
    while True:
        try:
            conn = get_db()
            subs = conn.execute(FUTURES_PUSH_SUBS_SQL).fetchall()
            try:
                targets = conn.execute("SELECT * FROM push_watch_targets WHERE enabled=1").fetchall()
            except Exception:
                targets = []
            preset_rows = conn.execute("SELECT * FROM presets").fetchall()
            conn.close()
            custom_map = {}
            for pr in preset_rows:
                try:
                    p_cfg = json.loads(pr["config_json"] or "{}")
                except Exception:
                    p_cfg = {}
                custom_map[pr["id"]] = {
                    "name": pr["name"],
                    "ema_fast": pr["ema_fast"],
                    "ema_slow": pr["ema_slow"],
                    "band_mult": pr["band_mult"],
                    "config": p_cfg,
                }
            if subs or targets:
                # 이번 순회에서 마스터 알림함에 적재한 해외선물 타점(같은 타점/메시지당 1건만 적재)
                master_inbox_sent = set()
                # 관리 타깃(고객·제주04)이 있는 actor: 다중 종목·봉 타깃으로만 발송(기존 단일 구독과 중복 방지)
                target_actors = {(t["actor"] or "") for t in targets}
                pairs = set()
                for r in subs:
                    if (r["actor"] or "") in target_actors:
                        continue
                    tfs = all_tfs if r["tf"] == "ALL" else [r["tf"]]
                    for tf_item in tfs:
                        pairs.add((r["sym"], tf_item))
                for t in targets:
                    pairs.add((t["sym"], t["tf"]))
                quotes = {}
                for sym, tf in pairs:
                    if tf == "1d":
                        cached = daily_quote_cache.get((sym, tf))
                        if cached and (time.time() - cached[0] < 180):
                            quotes[(sym, tf)] = cached[1]
                            continue
                    try:
                        r = requests.get(
                            f"http://127.0.0.1:{port}/api/quote",
                            params={"sym": sym, "tf": tf},
                            headers={"X-Staff-Id": "MASTER", "X-Staff-Pass": MASTER_PIN},
                            timeout=10,
                        )
                        qd = r.json()
                        if qd.get("ok"):
                            quotes[(sym, tf)] = qd
                            if tf == "1d":
                                daily_quote_cache[(sym, tf)] = (time.time(), qd)
                    except Exception:
                        pass
                for r in subs:
                    if (r["actor"] or "") in target_actors:
                        continue
                    tfs = all_tfs if r["tf"] == "ALL" else [r["tf"]]
                    raw_last = r["last_sig"] or ""
                    if r["tf"] == "ALL":
                        try:
                            sig_map = json.loads(raw_last) if raw_last.startswith("{") else {}
                        except Exception:
                            sig_map = {}
                    else:
                        sig_map = {r["tf"]: raw_last}
                    changed = False
                    target_url = f"/?uid={r['actor'][5:]}" if (r["actor"] or "").startswith("CUST:") else "/"
                    for tf_item in tfs:
                        qd = quotes.get((r["sym"], tf_item))
                        if not qd:
                            continue
                        sig = _detect_latest_signal(qd, r["preset"], custom_map)
                        if not sig:
                            continue
                        sig_key, title, body = sig
                        if sig_key != sig_map.get(tf_item):
                            ok, err = send_web_push(
                                r["sub_json"],
                                title,
                                body,
                                url=target_url,
                                tag=f"gsi-{r['sym']}-{tf_item}",
                            )
                            if ok:
                                sig_map[tf_item] = sig_key
                                changed = True
                                # 마스터(actor='MASTER')에게 발송된 해외선물 타점만 알림함에 1건 적재
                                if r["actor"] == "MASTER":
                                    _push_watcher_record_futures_inbox(
                                        r["actor"], r["sym"], tf_item, sig_key, title, body, target_url, master_inbox_sent
                                    )
                            elif err and err[0] in (404, 410):
                                c2 = get_db()
                                c2.execute("DELETE FROM push_subscriptions WHERE id=?", (r["id"],))
                                c2.commit()
                                c2.close()
                                changed = False
                                break
                    if changed:
                        new_last = json.dumps(sig_map, ensure_ascii=False) if r["tf"] == "ALL" else sig_map.get(r["tf"], "")
                        c2 = get_db()
                        c2.execute("UPDATE push_subscriptions SET last_sig=? WHERE id=?", (new_last, r["id"]))
                        c2.commit()
                        c2.close()
                # ---- 관리 타깃(actor별 다중 종목·봉): 타깃마다 신호 감지 → actor의 모든 활성 기기로 발송 ----
                if targets:
                    endpoints_by_actor = {}
                    for r in subs:
                        endpoints_by_actor.setdefault(r["actor"] or "", []).append(r)
                    dead_ids = set()
                    for t in targets:
                        qd = quotes.get((t["sym"], t["tf"]))
                        if not qd:
                            continue
                        sig = _detect_latest_signal(qd, t["preset"] or "jeju04_bb60_macd", custom_map)
                        if not sig:
                            continue
                        sig_key, title, body = sig
                        if sig_key == (t["last_sig"] or ""):
                            continue
                        eps = [r for r in (endpoints_by_actor.get(t["actor"] or "") or []) if r["id"] not in dead_ids]
                        if not eps:
                            # 아직 그 actor의 알림 기기가 없음 → last_sig를 공개하지 않고 다음 순회로 넘김
                            # (나중에 기기를 등록하면 현재 최신 타점을 1번 받게 됨)
                            continue
                        target_url = f"/?uid={t['actor'][5:]}" if (t["actor"] or "").startswith("CUST:") else "/"
                        sent_ok = False
                        for r in eps:
                            ok, err = send_web_push(
                                r["sub_json"],
                                title,
                                body,
                                url=target_url,
                                tag=f"gsi-{t['sym']}-{t['tf']}",
                            )
                            if ok:
                                sent_ok = True
                            elif err and err[0] in (404, 410):
                                dead_ids.add(r["id"])
                                c2 = get_db()
                                c2.execute("DELETE FROM push_subscriptions WHERE id=?", (r["id"],))
                                c2.commit()
                                c2.close()
                        if sent_ok:
                            c2 = get_db()
                            c2.execute("UPDATE push_watch_targets SET last_sig=? WHERE id=?", (sig_key, t["id"]))
                            c2.commit()
                            c2.close()
        except Exception:
            pass
        time.sleep(60)


# ===========================================================================
# MASTER-ONLY HIDDEN SCALP RADAR (hero: 해외선물 기존 화면과 완전 분리)
# - 모든 신규 API는 X-Master-Pin == MASTER_PIN 이 아니면 401
# - 코인   : 업비트 공개 API 실시간 (캐시 35초)
# - 국내주식: 네이버 금융 공개 API 실시간 (캐시 45초), 실패 시 가짜 데이터 없이 liveAvailable=false
# - 원복   : 이 커밋을 git revert 1회 하면 기존 화면·API·푸시워처와 무관하게 제거됨
# ===========================================================================
RADAR_CACHE = {}
RADAR_CACHE_LOCK = threading.Lock()
RADAR_TTL = {"coin": 35, "kr": 45}
RADAR_FAIL_TTL = 15
RADAR_FORCE_MIN_GAP = 5
RADAR_MODE_LABEL = {"day": "장전/당일 포착", "close": "장마감 최고 구간"}
RADAR_STABLE_CODES = {"USDT", "USDC", "USDS", "DAI", "TUSD", "FDUSD", "PYUSD", "USDE", "USD1", "USDD", "GUSD", "USDP"}
RADAR_DISCLAIMER_LINE = "※ 투자 참고용 · 수익 보장 아님"
RADAR_DISCLAIMER = "※ 투자 참고용 · 수익 보장 아님\n※ 본 레이더는 공개 시세 데이터를 기반으로 거래대금·당일 변동폭·고점 대비 위치를 자동 요약한 참고 정보이며, 특정 종목의 매수·매도 추천이나 투자 권유가 아닙니다. 모든 매매 판단과 최종 투자 책임은 본인에게 있습니다."
# 캡틴 승인 통일 표기 (2026-12-22): 확정형 표현 제거 + 장중 최고 도달 팩트 + 고정 손절 참고선 -5%
RADAR_STOP_REF_PCT = -5.0
RADAR_STOP_REF_LABEL = "손절 참고선 -5%"


def _radar_rr_ratio(target_pct, stop_pct=None):
    """수익비 = |상단 목표%| / |손절 참고선%| (소수 1자리 반올림).
    예: 코인 10 / 5 = 2.0 : 1 · 국내주식 7 / 5 = 1.4 : 1
    """
    try:
        t = abs(float(target_pct))
        s = abs(float(RADAR_STOP_REF_PCT if stop_pct is None else stop_pct))
        if t <= 0 or s <= 0:
            return 0.0
        return round(t / s, 1)
    except Exception:
        return 0.0


# 상단 목표 구간(고정) — 하단 기준은 통일된 `손절 참고선 -5%`(RADAR_STOP_REF_PCT) 하나만 쓴다.
# 수익비는 목표% / |손절 참고선%| 공식 하나에서 나온다 (코인 2.0 : 1 · 국내주식 1.4 : 1).
RADAR_TARGET_PCT = {"coin": 10.0, "kr": 7.0}
# 오늘 신호 TOP 3 카드와 12월 성적표가 같은 기준을 씀
RADAR_PLAN = {
    kind: {
        "targetPct": tp,
        "lowerPct": RADAR_STOP_REF_PCT,
        "rrRatio": _radar_rr_ratio(tp, RADAR_STOP_REF_PCT),
    }
    for kind, tp in RADAR_TARGET_PCT.items()
}
RADAR_FORBIDDEN_COPY = (
    ("수익 확정", "장중 최고 도달"),
    ("수익확정", "장중 최고 도달"),
    ("실수익", "장중 최고 도달"),
    ("실 수익", "장중 최고 도달"),
    ("확정 수익", "장중 최고 도달"),
    ("확정수익", "장중 최고 도달"),
    ("수익률 확정", "장중 최고 도달"),
)
# 매수 가능 종목 필터 (당일 포착 live 모드) — 실제로 매수 가능한 종목만 남긴다
# - KR(2026-12-28 캡틴 승인 · 저변동 안정형): 당일 등락률 +1.0~+7.0% · 고저 변동폭 8.0% 이하 · 시가 갭 +4.0% 이하.
#   통과 종목이 3개 미만이면 1차 완화(0.5~9.0% · 10.0% · 5.0%) → 기존 limitUp/gapUp 필터 순으로 폴백.
#   상승제한(+29% 이상)·거래정지·무효 시세는 전 단계 공통 제외.
# - 코인: 09:00 시가 대비 +30% 이상 수직 추격 제외 (거래대금 하한 필터 없음 — 캡틴 지시 2026-12-22) — 변경 없음.
RADAR_BUY_FILTER = {
    "kr": {
        "limitUpChgPct": 29.0,
        "gapUpPct": 4.0,
        "minChgPct": 1.0,
        "maxChgPct": 7.0,
        "maxRangePct": 8.0,
        # 1차 완화(장 초반 통과 종목 < 3 폴백)
        "relaxMinChgPct": 0.5,
        "relaxMaxChgPct": 9.0,
        "relaxMaxRangePct": 10.0,
        "relaxGapUpPct": 5.0,
        # 최종 폴백 — 기존 limitUp/gapUp 기준 (2026-12-28 이전 동작)
        "legacyGapUpPct": 10.0,
    },
    "coin": {"chaseOpenChgPct": 30.0},
}
RADAR_FILTER_LABEL = {
    "limitUp": "상승제한",
    "gapUp": "시가갭",
    "halted": "거래정지",
    "invalid": "무효시세",
    "chase": "수직추격",
    "chgLow": "하락·보합",
    "chgHigh": "당일 급등",
    "rangeHigh": "변동폭 과다",
}
RADAR_KR_FILTER_STAGES = ("strict", "relax", "legacy")
RADAR_KR_FILTER_STAGE_LABEL = {
    "strict": "저변동 안정형",
    "relax": "1차 완화",
    "legacy": "기존 필터",
}


def _radar_guard():
    pin = request.headers.get("X-Master-Pin", "")
    if not pin or pin != MASTER_PIN:
        return jsonify(ok=False, error="캡틴 마스터 비밀번호가 필요합니다."), 401
    return None


def _radar_read_guard():
    """읽기 전용 레이더 공개 범위(마스터 · 인증 직원 · 활성 고객).
    - 마스터: X-Master-Pin == MASTER_PIN
    - 직원: X-Staff-Id / X-Staff-Pass (활성 직원 계정)
    - 고객: X-Customer-Uid (licenses 활성 계정만)
    반환: (auth dict, None) 또는 (None, error response)
    마스터 쓰기 API(_radar_guard)는 그대로 X-Master-Pin 전용을 유지한다.
    """
    pin = request.headers.get("X-Master-Pin", "")
    if pin and pin == MASTER_PIN:
        return {"role": "master", "staffId": "MASTER", "master": True, "vip": True}, None
    staff_id = unquote(request.headers.get("X-Staff-Id", "")).strip()
    passcode = request.headers.get("X-Staff-Pass", "").strip()
    if staff_id or passcode:
        auth = verify_staff_or_master(staff_id, passcode)
        if auth:
            return {
                "role": auth["role"], "staffId": auth["staffId"], "staffName": auth["staffName"],
                "master": auth["role"] == "master", "vip": True,
            }, None
        return None, (jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401)
    uid = unquote(request.headers.get("X-Customer-Uid", "")).strip()
    if uid:
        conn = get_db()
        try:
            row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
        finally:
            conn.close()
        if not row:
            return None, (jsonify(ok=False, error="등록되지 않았거나 만료된 고객 코드입니다."), 401)
        lic = row_to_dict(row)
        if not lic.get("active"):
            return None, (jsonify(ok=False, error=lic.get("reason") or "이용이 제한된 계정입니다."), 403)
        return {
            "role": "customer", "uid": uid, "master": False,
            "vip": bool(lic.get("vip")), "curLots": lic.get("curLots", 0.0),
            "ownerStaff": row["created_by"] if "created_by" in row.keys() else "",
            "displayName": lic.get("displayName", ""),
        }, None
    return None, (jsonify(ok=False, error="인증이 필요합니다."), 401)


def _radar_mask_item(it):
    """비VIP 고객 응답에서 2·3위 종목명·가격을 서버 단계에서 제거(평문 비노출)."""
    it["name"] = "VIP 공개"
    if "code" in it:
        it["code"] = "••••"
    for k in ("price", "basePrice", "peakPrice", "targetPrice", "lowerPrice", "highPrice", "lowPrice", "refPrice", "maxPrice", "stopRefPrice", "entryPrice", "livePrice"):
        if k in it:
            it[k] = 0.0
    for k in ("priceText", "basePriceText", "peakPriceText", "targetPriceText", "lowerPriceText", "highText", "lowText", "refPriceText", "maxPriceText", "stopRefPriceText", "entryPriceText", "livePriceText"):
        if k in it:
            it[k] = "🔒 VIP"
    if "why" in it:
        it["why"] = ["🔒 VIP 회원 전용 — VIP에서 종목명·가격이 공개됩니다."]
    return it


def _radar_mask_for_non_vip(payload):
    if not payload:
        return payload
    out = copy.deepcopy(payload)
    for key in ("items", "lockedItems"):
        for it in out.get(key) or []:
            if isinstance(it, dict) and int(it.get("rank") or 0) not in (1,):
                _radar_mask_item(it)
    return out


# ===========================================================================
# MASTER-ONLY 알림함 (master_alert_inbox)
# - 마스터 로그인 화면 전용. 직원·회원·프리뷰 접근 불가.
# - 자동 적재 지점: POST /api/master/radar/alert/push, _push_watcher_loop(actor='MASTER' 한정)
# ===========================================================================
MASTER_ALERT_MARKETS = ("kr", "coin", "futures", "system")
MASTER_ALERT_BOTH_LABEL = "both"


def _master_alert_inbox_add(market, title, body, url="/", tag="", audience="master", target_uid="", meta=None):
    """알림함에 1건 적재. 실패해도 원래 알림 발송을 막지 않는다.
    audience: master(기존 마스터 전용) | public(전 직원·전 활성 고객 공개) | staff | direct(target_uid 고객 1명)
    """
    m = str(market or "system").strip().lower()
    if m == "both":
        m = "system"
    if m not in MASTER_ALERT_MARKETS:
        m = "system"
    t = str(title or "").strip()[:200]
    b = str(body or "").strip()[:1000]
    if not t:
        return None
    u = str(url or "/").strip()[:300] or "/"
    tg = str(tag or "").strip()[:120]
    aud = str(audience or "master").strip().lower()
    if aud not in ("master", "public", "staff", "direct"):
        aud = "master"
    tgt = str(target_uid or "").strip()[:120]
    if aud == "direct" and not tgt:
        aud = "master"
    try:
        meta_json = json.dumps(meta or {}, ensure_ascii=False)[:20000]
    except Exception:
        meta_json = "{}"
    try:
        conn = get_db()
        try:
            cur = conn.execute(
                "INSERT INTO master_alert_inbox (market, title, body, url, tag, is_read, created_at, audience, target_uid, meta_json) "
                "VALUES (?, ?, ?, ?, ?, 0, ?, ?, ?, ?)",
                (m, t, b, u, tg, datetime.now(KST).isoformat(timespec="seconds"), aud, tgt, meta_json),
            )
            conn.commit()
            return cur.lastrowid
        finally:
            conn.close()
    except Exception:
        return None


def _push_watcher_record_futures_inbox(actor, sym, tf_item, sig_key, title, body, url, sent_keys):
    """_push_watcher_loop 해외선물 타점 푸시 성공 시 알림함 적재.
    - actor == 'MASTER'에게 발송된 경우에만 1건 INSERT (직원·고객 구독자는 절대 적재 안 함)
    - sent_keys(이번 순회 set)로 같은 타점/메시지 중복 폭주 방지
    """
    if actor != "MASTER":
        return None
    key = f"{sym}|{tf_item}|{sig_key}"
    if key in sent_keys:
        return None
    sent_keys.add(key)
    return _master_alert_inbox_add("futures", title, body, url=url, tag=f"gsi-{sym}-{tf_item}")


def _master_alert_counts(conn):
    """알림함 안 읽은 수(마스터 화면): 전체 + 시장별(kr/coin/futures). 고객 지정(direct) 알림은 제외."""
    total = conn.execute(
        "SELECT COUNT(*) FROM master_alert_inbox WHERE is_read=0 AND COALESCE(audience,'master') != 'direct'"
    ).fetchone()[0]
    by = {"kr": 0, "coin": 0, "futures": 0}
    for row in conn.execute(
        "SELECT market, COUNT(*) AS c FROM master_alert_inbox WHERE is_read=0 AND COALESCE(audience,'master') != 'direct' GROUP BY market"
    ).fetchall():
        if row["market"] in by:
            by[row["market"]] = row["c"]
    return total, by


# ===========================================================================
# 회의용 읽기 전용 임시 미리보기 (?preview=<토큰>)
# - 직원 회의에서 마스터 로그인 없이 레이더·성적표 화면만 보여주는 용도
# - 읽기 전용 GET 3개(/api/preview/radar/coin|kr|scorecard)만 프리뷰 토큰 허용
# - 신청·발송·삭제(reports/report/notify/status/delete)는 기존 _radar_guard() 전용(프리뷰 토큰 401)
# - 회의 후 즉시 닫기: Render 환경변수 GSI_PREVIEW_ENABLED=0 또는 이 커밋 git revert 1회
# - 토큰: GSI_PREVIEW_TOKEN 우선, 미설정 시 기본 토큰(20자 랜덤). 16자 미만이면 비활성.
# - 프리뷰 토큰은 localStorage에 저장하지 않음(URL ?preview= 로만 동작)
# ===========================================================================
PREVIEW_ENABLED = os.environ.get("GSI_PREVIEW_ENABLED", "1").strip().lower() not in ("0", "false", "off", "no")
PREVIEW_TOKEN_DEFAULT = "7smomUrFcusSCO6bLGX3"
PREVIEW_TOKEN = (os.environ.get("GSI_PREVIEW_TOKEN") or PREVIEW_TOKEN_DEFAULT).strip()
PREVIEW_MIN_TOKEN_LEN = 16


def _preview_active():
    return bool(PREVIEW_ENABLED and len(PREVIEW_TOKEN) >= PREVIEW_MIN_TOKEN_LEN)


def _preview_token_valid(tok):
    tok = (tok or "").strip()
    if not _preview_active() or not tok:
        return False
    return secrets.compare_digest(tok, PREVIEW_TOKEN)


def _preview_request_token():
    tok = (request.headers.get("X-Preview-Token") or "").strip()
    if not tok:
        tok = (request.args.get("preview") or "").strip()
    return tok


def _preview_guard():
    if not _preview_active():
        return jsonify(ok=False, error="미리보기가 닫혀 있습니다."), 401
    if not _preview_token_valid(_preview_request_token()):
        return jsonify(ok=False, error="미리보기 토큰이 필요합니다."), 401
    return None


# 회의용 미리보기(국내주식·코인 탭 하단)에 정적으로만 보여 주는 읽기 전용 예시 브리핑 카드.
# 실제 stock_reports DB·마스터 접수 큐·신청/수정/삭제/알림 기능과 전혀 연결되지 않는다.
PREVIEW_BRIEF_EXAMPLE_HTML = '''
    <!-- [preview-readonly] 보유 종목 방향성 브리핑 예시 (정적 예시 데이터 · 입력/수정/삭제/발송 버튼 없음) -->
    <div class="card gold-card" id="previewBriefExampleCard">
      <div class="radar-head">
        <div class="radar-title">📝 보유 종목 방향성 브리핑 예시</div>
        <div style="display:flex; gap:5px; flex-wrap:wrap; justify-content:flex-end; align-items:center;">
          <span class="radar-badge gold" id="previewBriefStatusBadge">예시 브리핑 · 알림완료</span>
          <span class="radar-badge" id="previewBriefReadonlyChip">읽기 전용</span>
        </div>
      </div>
      <div class="rep-sub">담당 전문가 확인 후 앞으로의 흐름·주요 시나리오 알림</div>
      <div class="card" style="margin-top:10px; padding:11px 12px; background:rgba(0,0,0,0.22); border:1px solid var(--border);">
        <div style="display:flex; justify-content:space-between; align-items:center; gap:6px; flex-wrap:wrap;">
          <div style="font-size:14px; font-weight:800; color:var(--text);">트론 <span style="font-size:10.5px; color:var(--muted); font-weight:700;">코인</span></div>
          <span class="radar-badge green" id="previewBriefDoneBadge">알림완료</span>
        </div>
        <div class="radar-meta" style="margin-top:6px;">
          <span class="radar-badge">매수가 300원</span>
          <span class="radar-badge">수량 100,000개</span>
          <span class="radar-badge">투자금액 30,000,000원</span>
        </div>
        <div id="previewBriefBody" style="margin-top:9px; padding:10px 11px; border-radius:10px; background:rgba(229,193,88,0.08); border:1px solid var(--gold-border); font-size:12px; line-height:1.65; color:var(--text);">
          지금 트론(378원)은 최근 5일째 377~386원 사이에서 힘겨루기 중이에요. 거래대금도 15.7억 수준으로 잠잠해서 아직 방향을 확 잡진 못한 흐름입니다.<br>
          우선 385~386원 위를 거래량 실리면서 뚫어 주는지부터 보면 좋을 것 같아요. 거기 안착하면 400원대(30일 고점 426원)까지 시야가 열리거든요. 반대로 14일 평균인 374원이 밀리면 아래 350원 부근까지 열어 두고 느긋하게 지켜보는 구간입니다.<br>
          요즘처럼 지루한 장엔 조급해하지 마시고 위아래 핵심 자리만 체크해 보세요!
          <div style="margin-top:6px; font-size:10.5px; color:var(--muted);">※ 시황 참고용 의견이며 매매 지시·투자 자문이 아닙니다.</div>
        </div>
      </div>
      <div class="radar-legend">※ 회의용 미리보기용 예시 브리핑입니다. 실제 접수·수정·알림 발송 기능은 제공하지 않습니다.</div>
    </div>'''


MASTER_EVENT_BTN_RE = re.compile(r'<button[^>]*id="masterEventBtn".*?</button>\s*', re.S)
# 이벤트 모달 전체(2027 신규 4종 + 참여 신청 모달): 미리보기(?preview=) 응답에서만 통째로 제거
EVENT_MODAL_RE = re.compile(r'<!-- EVENT_MODAL_START -->.*?<!-- EVENT_MODAL_END -->\s*', re.S)
# 고객(?uid=) 응답에서 제거할 마스터 전용 부분(탭 · 4종 이벤트 신청 내역 · 지급 관리)
EV_MODAL_MASTER_TABS_RE = re.compile(r'<!-- EV_MASTER_TABS_START -->.*?<!-- EV_MASTER_TABS_END -->\s*', re.S)
EV_MODAL_MASTER_APPLYLIST_RE = re.compile(r'<!-- EV_MASTER_APPLYLIST_START -->.*?<!-- EV_MASTER_APPLYLIST_END -->\s*', re.S)
EV_MODAL_MASTER_ADMIN_RE = re.compile(r'<!-- EV_MASTER_ADMIN_START -->.*?<!-- EV_MASTER_ADMIN_END -->\s*', re.S)
# 컬쳐캐피탈 VIP 분석카드 섹션·확대 모달: 회의용 미리보기(?preview=) 응답에서 완전히 제거
VIP_OVERSEAS_SECTION_RE = re.compile(
    r'<!-- VIP_OVERSEAS_SECTION_START -->.*?<!-- VIP_OVERSEAS_SECTION_END -->\s*',
    re.S,
)
VIP_OVERSEAS_ZOOM_RE = re.compile(
    r'<!-- VIP_OVERSEAS_ZOOM_START -->.*?<!-- VIP_OVERSEAS_ZOOM_END -->\s*',
    re.S,
)


def _strip_vip_overseas_html(html):
    """컬쳐캐피탈 VIP 분석카드 섹션·확대 모달을 HTML에서 완전히 제거한다(미리보기 전용)."""
    html = VIP_OVERSEAS_SECTION_RE.sub("", html, count=1)
    html = VIP_OVERSEAS_ZOOM_RE.sub("", html, count=1)
    return html


def _strip_customer_event_master_html(html):
    """?uid= 고객 응답용: 2027 신규 4종 이벤트(🎁)는 전 회원 공개라 유지하고,
    마스터 전용 탭(신청 내역·지급 관리)과 마스터 전용 패널 마크업만 제거한다."""
    html = EV_MODAL_MASTER_TABS_RE.sub("", html, count=1)
    html = EV_MODAL_MASTER_APPLYLIST_RE.sub("", html, count=1)
    html = EV_MODAL_MASTER_ADMIN_RE.sub("", html, count=1)
    return html


def _strip_master_event_html(html):
    """회의용 미리보기(?preview=) 응답: 이벤트 버튼·모달·컬쳐캐피탈 VIP 분석카드를 완전히 제거한다."""
    html = MASTER_EVENT_BTN_RE.sub("", html, count=1)
    html = EVENT_MODAL_RE.sub("", html, count=1)
    html = _strip_vip_overseas_html(html)
    return html


def _apply_preview_mode_html(html):
    """프리뷰 HTML: 본문 마커 + 직원 게이트/브리핑 요청 폼·마스터 큐 마크업 제거(읽기 전용).
    요청 폼·마스터 큐 대신 읽기 전용 예시 브리핑 카드(트론)를 정적으로 심는다."""
    html = html.replace("<body>", '<body class="preview-mode" data-preview-mode="1">', 1)
    # 마스터 전용 이벤트(🎁) 버튼·모달: 프리뷰 HTML에서 완전 제외(이벤트·신청 모달·VIP 시각 카드 비노출)
    html = _strip_master_event_html(html)
    # 임직원 로그인 게이트: 내용 제거하고 inert placeholder만 유지
    html = re.sub(
        r'<div class="lock-overlay" id="staffGateOverlay".*?(?=<div class="lock-overlay" id="lockOverlay">)',
        '<div id="staffGateOverlay" hidden></div>\n\n',
        html,
        count=1,
        flags=re.S,
    )
    # 보유 종목 방향성 브리핑 요청 폼 + 내 요청 내역 + 마스터 접수 현황: 프리뷰에서 완전 제외하고,
    # 그 자리에 실제 큐와 무관한 정적 예시 카드만 대신 배치한다.
    html = re.sub(
        r'<!-- 보유 종목 방향성 브리핑 요청:.*?(?=\n  </div>\n\n  <div id="futuresView")',
        lambda _m: PREVIEW_BRIEF_EXAMPLE_HTML,
        html,
        count=1,
        flags=re.S,
    )
    # 마스터 전용 종목분석(📊) 모달: 프리뷰 HTML에서 완전 제외(마스터 기능 비노출)
    html = re.sub(
        r'<!-- ===== 마스터 전용 종목분석 모달.*?(?=<div class="modal-bg" id="installModal")',
        "",
        html,
        count=1,
        flags=re.S,
    )
    return html


def _radar_kst_str(dt=None):
    return (dt or datetime.now(KST)).strftime("%Y-%m-%d %H:%M:%S KST")


def _radar_num(v):
    try:
        if v is None:
            return None
        if isinstance(v, (int, float)):
            return float(v)
        s = str(v).replace(",", "").strip()
        if not s or s in ("N/A", "-"):
            return None
        return float(s)
    except Exception:
        return None


def _radar_eok(won):
    try:
        won = float(won)
    except Exception:
        return "-"
    if won >= 1e12:
        jo = int(won // 1e12)
        eok = int((won % 1e12) // 1e8)
        return f"{jo:,}조 {eok:,}억" if eok else f"{jo:,}조"
    if won >= 1e8:
        return f"{won / 1e8:,.0f}억"
    if won >= 1e4:
        return f"{won / 1e4:,.0f}만"
    return f"{won:,.0f}"


def _radar_price_text(p):
    try:
        p = float(p)
    except Exception:
        return "-"
    if p >= 100:
        return f"{p:,.0f}원"
    if p >= 1:
        return f"{p:,.2f}".rstrip("0").rstrip(".") + "원"
    return f"{p:,.4f}".rstrip("0").rstrip(".") + "원"


def _radar_reach_text(pct, digits=1):
    """통일 표기: `기준가 대비 장중 최고 도달 +X.X%` (실제 고가·관측 최고 기준, 없으면 '-')."""
    try:
        return f"포착가 대비 장중 최고 도달 {float(pct):+.{digits}f}%"
    except Exception:
        return "포착가 대비 장중 최고 도달 -"


def _radar_stop_ref_fields(base_price):
    """고정 기준 안내 `손절 참고선 -5%` + 기준가 대비 가격(사실 계산)."""
    base = _radar_num(base_price)
    out = {
        "stopRefPct": RADAR_STOP_REF_PCT,
        "stopRefLabel": RADAR_STOP_REF_LABEL,
        "disclaimerLine": RADAR_DISCLAIMER_LINE,
    }
    if base and base > 0:
        sp = round(base * (1.0 + RADAR_STOP_REF_PCT / 100.0), 4)
        out["stopRefPrice"] = sp
        out["stopRefPriceText"] = _radar_price_text(sp)
    else:
        out["stopRefPrice"] = None
        out["stopRefPriceText"] = "-"
    return out


def _radar_sanitize_copy(text):
    """알림·문구에서 확정형 표현(수익 확정 / 실수익 등)을 중립 표기로 치환."""
    s = str(text or "")
    for bad, good in RADAR_FORBIDDEN_COPY:
        s = s.replace(bad, good)
    return s


def _radar_append_disclaimer(text, limit=None):
    """하단 1줄 면책 문구가 없으면 붙인다(중복 방지)."""
    s = str(text or "").rstrip()
    if RADAR_DISCLAIMER_LINE in s:
        return s[:limit] if limit else s
    if limit:
        room = limit - len(RADAR_DISCLAIMER_LINE) - 1
        if room > 0 and len(s) > room:
            s = s[:room].rstrip()
    return (s + "\n" + RADAR_DISCLAIMER_LINE) if s else RADAR_DISCLAIMER_LINE


def _radar_normalize_locked_item(item, kind=None):
    """고정 픽 항목에 통일 필드(max_pct/maxReach/stopRef/disclaimer)를 보장한다.
    - 하단 기준은 항상 `손절 참고선 -5%`(RADAR_STOP_REF_PCT) 하나로 통일:
      lowerPct / lowerPrice / lowerPriceText 가 stopRefPct / stopRefPrice / stopRefPriceText 와 일치한다.
    - 수익비는 targetPct / |RADAR_STOP_REF_PCT| 로 동적 계산한다.
      → 예전에 -3.5% · 2:1 로 저장된 오늘 고정 픽도 국내주식 1.4:1 / 코인 2:1 로 보정된다.
    """
    it = dict(item or {})
    # 종목 등급(entryGrade) 표기 제거 — 오전에 저장된 고정 픽 items_json 에 남아 있어도 응답에서 뺀다 (2026-12-24)
    it.pop("entryGrade", None)
    it.pop("_vp", None)
    ref = _radar_num(it.get("refPrice"))
    mp = it.get("max_pct")
    if mp is None:
        mp = it.get("maxPct")
    mp = _radar_num(mp)
    mp = round(max(0.0, mp), 2) if mp is not None else 0.0
    it["max_pct"] = mp
    it["maxPct"] = mp
    it["maxReachPct"] = mp
    it["maxReachText"] = _radar_reach_text(mp)
    mx = _radar_num(it.get("maxPrice"))
    if mx is None or mx <= 0:
        mx = ref if (ref and ref > 0) else None
    if mx is not None:
        it["maxPrice"] = round(mx, 4)
        it["maxPriceText"] = _radar_price_text(mx)
    else:
        it["maxPrice"] = None
        it["maxPriceText"] = "-"
    if ref and ref > 0:
        it["entryPrice"] = round(ref, 4)
        it["entryPriceText"] = _radar_price_text(ref)
    # 기준 플랜(목표%·수익비·하단 기준)을 통일 공식으로 다시 맞춘다.
    plan = RADAR_PLAN.get(kind) if kind in RADAR_PLAN else None
    tp = _radar_num(it.get("targetPct"))
    if not tp or tp <= 0:
        if plan:
            tp = plan["targetPct"]
        else:
            tp = 10.0 if str(it.get("code") or "").startswith("KRW-") else RADAR_TARGET_PCT["kr"]
    tp = round(abs(tp), 2)
    it["targetPct"] = tp
    it["lowerPct"] = RADAR_STOP_REF_PCT
    it["rrRatio"] = _radar_rr_ratio(tp, RADAR_STOP_REF_PCT)
    if ref and ref > 0:
        t_price = round(ref * (1.0 + tp / 100.0), 4)
        l_price = round(ref * (1.0 + RADAR_STOP_REF_PCT / 100.0), 4)
        it["targetPrice"] = t_price
        it["targetPriceText"] = _radar_price_text(t_price)
        it["lowerPrice"] = l_price
        it["lowerPriceText"] = _radar_price_text(l_price)
    it.update(_radar_stop_ref_fields(ref))
    return it


def _radar_pos_label(pos):
    if pos >= 97:
        return "당일 고점 부근 유지"
    if pos >= 90:
        return "당일 고점 가까움"
    if pos >= 75:
        return "당일 고점 아래 중상단"
    if pos >= 55:
        return "당일 중단"
    return "당일 고점 대비 눌림"


def _radar_asc_pct(sorted_vals, v):
    import bisect
    n = len(sorted_vals)
    if n <= 0:
        return 0.0
    return bisect.bisect_right(sorted_vals, v) / float(n)


def _radar_why_lines(kind, r, universe_label):
    val_lbl = "24시간 거래대금" if kind == "coin" else "당일 거래대금"
    base_lbl = (r.get("baseLabel") or "시가 기준").replace(" 기준", " 대비")
    gain_now = r.get("gainNowPct")
    if gain_now is None:
        gain_now = r["openChgPct"]
    return [
        f"① 거래대금 쏠림 — {val_lbl} {r['valueText']}원 · {universe_label} 상위 {r['volPct']}% 구간",
        f"② 당일 탄력 — 전일 대비 {r['chgPct']:+.2f}% · {base_lbl} {gain_now:+.2f}% · 고가-저가 변동폭 {r['rangePct']:.1f}%",
        f"③ 고점 대비 위치 — 현재가 {r['priceText']} · 당일 고가 {r['highText']}의 {r['posPct']:.1f}% ({_radar_pos_label(r['posPct'])})",
    ]


def _radar_fail_payload(kind, mode, notice, now=None):
    now = now or datetime.now(KST)
    return {
        "ok": True,
        "kind": kind,
        "mode": mode,
        "modeLabel": RADAR_MODE_LABEL.get(mode, mode),
        "liveAvailable": False,
        "live": False,
        "source": "업비트 공개 API (Upbit)" if kind == "coin" else "네이버 금융 실시간 시세 (Naver Finance)",
        "sourceShort": "UPBIT" if kind == "coin" else "NAVER",
        "marketStatus": "확인 불가",
        "dataTimeKst": "",
        "fetchedAtKst": _radar_kst_str(now),
        "fetchedAtIso": now.isoformat(timespec="seconds"),
        "cached": False,
        "notice": notice,
        "universe": 0,
        "items": [],
        "filteredCounts": {},
        "buyableFilter": {"applied": False, "mode": mode, "filteredCounts": {}, "note": "실시간 시세를 불러오지 못해 매수 가능 필터를 적용하지 않았습니다."},
        "disclaimer": RADAR_DISCLAIMER,
    }


def _radar_score(kind, mode, r, sorted_vals):
    vp = _radar_asc_pct(sorted_vals, r["value"])
    if kind == "coin":
        if mode == "close":
            return 0.45 * (r["pos"] / 100.0) + 0.30 * vp + 0.15 * min(r["chg"], 15) / 15.0 + 0.10 * min(r["rng"], 15) / 15.0
        return 0.30 * vp + 0.25 * min(r["rng"], 20) / 20.0 + 0.25 * min(r["chg"], 20) / 20.0 + 0.20 * (r["pos"] / 100.0)
    if mode == "close":
        return 0.45 * (r["pos"] / 100.0) + 0.30 * vp + 0.15 * min(r["chg"], 15) / 15.0 + 0.10 * min(r["rng"], 15) / 15.0
    return 0.30 * vp + 0.25 * min(r["rng"], 15) / 15.0 + 0.25 * min(r["chg"], 20) / 20.0 + 0.20 * (r["pos"] / 100.0)


# ===========================================================================
# 안정형 가중치 점수 (2026-12-23 도입)
# - 2026-12-28 캡틴 승인: 국내주식(kr) 당일(day) TOP 3 정렬을 이 저변동 안정형 점수로 전환.
#   (코인·close 모드는 기존 _radar_score 그대로 유지)
# - stablePreview 는 마스터 인증(/api/master/radar/*) 응답에만 노출하고
#   _radar_finish 에서 비마스터 응답·캐시 원본에서는 항상 제거한다.
# - 2026-12-24 캡틴 지시: 종목 등급 표기 제거 (안정형 점수 정렬만 유지)
# ===========================================================================
RADAR_STABLE_THRESHOLDS = {
    "kr": {
        # 국내주식 저변동 안정형 필터 기준과 일치 (chg 캡 5% · 7% 초과 과열 · rng 8% 초과 과열)
        "a_chg_hi": 7.0,
        "overheat_chg": 7.0, "overheat_rng": 8.0,
        "stable_chg_cap": 5.0, "stable_rng_max": 8.0,
    },
    "coin": {
        "a_chg_hi": 11.0,
        "overheat_chg": 18.0, "overheat_rng": 24.0,
        "stable_chg_cap": 8.0, "stable_rng_max": 24.0,
    },
}
RADAR_STABLE_PROFILE_LABEL = "안정형 테스트"


def _radar_stable_score(kind, r, sorted_vals):
    """안정형 가중치 점수(마스터 테스트용) — 기존 _radar_score 와 별도.
    유동성(vp) 0.35 + 고점 대비 지지(pos) 0.35 + 절제된 상승탄력(chg, 상한 캡) 0.15
    + 완만한 변동성(1 - rng/max_rng) 0.15 - 과열 페널티.
    """
    th = RADAR_STABLE_THRESHOLDS.get(kind) or RADAR_STABLE_THRESHOLDS["coin"]
    vp = _radar_asc_pct(sorted_vals, r["value"])
    pos = max(0.0, min(100.0, float(r.get("pos") or 0.0))) / 100.0
    chg = max(0.0, float(r.get("chg") or 0.0))
    rng = max(0.0, float(r.get("rng") or 0.0))
    chg_cap = th["stable_chg_cap"]
    if chg <= chg_cap:
        chg_comp = max(0.0, chg) / chg_cap if chg_cap > 0 else 0.0
    elif chg <= th["a_chg_hi"]:
        chg_comp = 1.0  # 건전한 상승 구간까지는 만점(상한 캡)
    elif chg < th["overheat_chg"]:
        # 추격 구간: 과열 임계값에 가까울수록 상승탄력 가점을 선형 축소
        span = max(1e-6, th["overheat_chg"] - th["a_chg_hi"])
        chg_comp = max(0.0, 1.0 - (chg - th["a_chg_hi"]) / span)
    else:
        chg_comp = 0.0
    max_rng = th["stable_rng_max"]
    calm_comp = 1.0 - min(rng, max_rng) / max_rng if max_rng > 0 else 0.0
    score = 0.35 * vp + 0.35 * pos + 0.15 * chg_comp + 0.15 * calm_comp
    # 과열 페널티 — 추격 급등·과변동 종목은 순위에서 밀어낸다
    over = 0.0
    if chg > th["overheat_chg"]:
        over += min(1.0, (chg - th["overheat_chg"]) / (th["overheat_chg"] * 0.5))
    if rng > th["overheat_rng"]:
        over += min(1.0, (rng - th["overheat_rng"]) / (th["overheat_rng"] * 0.5))
    score -= 0.30 * min(1.0, over)
    if chg <= 0:
        score -= 0.20
    return max(0.0, score)


def _radar_kr_gap(r):
    gap = r.get("gap")
    if gap is None:
        op, pc = r.get("open"), r.get("prevClose")
        if op and op > 0 and pc and pc > 0:
            gap = (op / pc - 1.0) * 100.0
    return gap


def _radar_kr_stage_check(r, stage):
    """국내주식(day) 필터 단계별 판정. (통과 여부, 제외 사유 key) 반환.
    strict : 저변동 안정형 — chg +1.0~+7.0% · rng <= 8.0% · gap <= +4.0%
    relax  : 1차 완화     — chg +0.5~+9.0% · rng <= 10.0% · gap <= +5.0%
    legacy : 기존 필터     — 상승제한(+29%) · 시가갭(+10%) 만 (2026-12-28 이전 동작)
    invalid / halted / limitUp 은 모든 단계 공통 제외.
    """
    cfg = RADAR_BUY_FILTER["kr"]
    price = r.get("price")
    val = r.get("value")
    if not price or price <= 0 or not val or val <= 0:
        return False, "invalid"
    if r.get("halted"):
        return False, "halted"
    chg = float(r.get("chg") or 0.0)
    if chg >= cfg["limitUpChgPct"]:
        return False, "limitUp"
    gap = _radar_kr_gap(r)
    rng = float(r.get("rng") or 0.0)
    if stage == "strict":
        if chg < cfg["minChgPct"]:
            return False, "chgLow"
        if chg > cfg["maxChgPct"]:
            return False, "chgHigh"
        if rng > cfg["maxRangePct"]:
            return False, "rangeHigh"
        if gap is not None and gap > cfg["gapUpPct"]:
            return False, "gapUp"
        return True, None
    if stage == "relax":
        if chg < cfg["relaxMinChgPct"]:
            return False, "chgLow"
        if chg > cfg["relaxMaxChgPct"]:
            return False, "chgHigh"
        if rng > cfg["relaxMaxRangePct"]:
            return False, "rangeHigh"
        if gap is not None and gap > cfg["relaxGapUpPct"]:
            return False, "gapUp"
        return True, None
    # legacy — 기존 limitUp/gapUp 필터
    if gap is not None and gap >= cfg["legacyGapUpPct"]:
        return False, "gapUp"
    return True, None


def _radar_kr_filter_detail(rows):
    """국내주식(day) 3단계 폴백 필터.
    strict 통과 >= 3 이면 strict, 미만이면 relax, 그래도 < 3 이면 legacy 순으로 채택.
    반환: {rows, counts, stage, label, stageCounts}
    - counts: 채택 단계의 사유별 제외 수
    - stageCounts: 계산된 각 단계의 통과 종목 수 (strict / relax / legacy)
    """
    stage_counts = {}
    stage_reasons = {}
    chosen = None
    chosen_rows = []
    for stage in RADAR_KR_FILTER_STAGES:
        passed = []
        reasons = {}
        for r in rows:
            ok, reason = _radar_kr_stage_check(r, stage)
            if ok:
                passed.append(r)
            else:
                reasons[reason] = reasons.get(reason, 0) + 1
        stage_counts[stage] = len(passed)
        stage_reasons[stage] = reasons
        chosen = stage
        chosen_rows = passed
        if len(passed) >= 3:
            break
    return {
        "rows": chosen_rows,
        "counts": stage_reasons.get(chosen, {}),
        "stage": chosen,
        "label": RADAR_KR_FILTER_STAGE_LABEL.get(chosen, chosen),
        "stageCounts": stage_counts,
    }


def _radar_kr_stage_meta(detail):
    """_radar_kr_filter_detail 결과 → (stage_info, notice) — 폴백 시 각 단계 통과 수를 투명하게 기록."""
    stage = detail["stage"]
    sc = detail["stageCounts"]
    info = {"stage": stage, "label": detail["label"], "stageCounts": dict(sc)}
    if stage == "strict":
        return info, ""
    trace = [f"엄격 {sc.get('strict', 0)}종목"]
    if "relax" in sc:
        trace.append(f"1차 완화 {sc.get('relax', 0)}종목")
    if "legacy" in sc:
        trace.append(f"기존 필터 {sc.get('legacy', 0)}종목")
    notice = (
        f"저변동 안정형 기준 통과 종목이 3개 미만이어서 {detail['label']} 기준으로 채웠습니다. ("
        + " → ".join(trace)
        + ")"
    )
    return info, notice


def _radar_filter_rows(kind, mode, rows):
    """매수 가능 종목 필터. (통과 rows, 사유별 제외 수 dict) 반환.
    close(장마감 회고) 모드는 필터 미적용 — 당일 실제 마감 상위 구간 그대로 노출.
    국내주식(day)은 저변동 안정형 3단계 폴백 필터(_radar_kr_filter_detail),
    코인(day)은 기존 수직 추격(+30%) 필터 그대로.
    """
    counts = {}
    if mode == "close":
        return list(rows), counts
    if kind == "kr":
        detail = _radar_kr_filter_detail(rows)
        return detail["rows"], dict(detail["counts"])

    def bump(key):
        counts[key] = counts.get(key, 0) + 1

    out = []
    for r in rows:
        price = r.get("price")
        val = r.get("value")
        if not price or price <= 0 or not val or val <= 0:
            bump("invalid")
            continue
        if r.get("halted"):
            bump("halted")
            continue
        ochg = r.get("ochg")
        if ochg is None and r.get("open") and r.get("open") > 0:
            ochg = (r.get("price") - r.get("open")) / r.get("open") * 100.0
        if ochg is not None and ochg >= RADAR_BUY_FILTER["coin"]["chaseOpenChgPct"]:
            bump("chase")
            continue
        out.append(r)
    return out, counts


def _radar_buyable_filter_meta(kind, mode, counts, stage_info=None):
    counts = dict(counts or {})
    if mode == "close":
        return {
            "applied": False,
            "mode": "close",
            "filteredCounts": counts,
            "note": "장마감 회고 모드 — 당일 마감 상위 구간을 필터 없이 그대로 표시합니다.",
        }
    if kind == "kr":
        cfg = RADAR_BUY_FILTER["kr"]
        rules = {
            "limitUpChgPct": cfg["limitUpChgPct"],
            "gapUpPct": cfg["gapUpPct"],
            "minChgPct": cfg["minChgPct"],
            "maxChgPct": cfg["maxChgPct"],
            "maxRangePct": cfg["maxRangePct"],
            "relax": {
                "minChgPct": cfg["relaxMinChgPct"],
                "maxChgPct": cfg["relaxMaxChgPct"],
                "maxRangePct": cfg["relaxMaxRangePct"],
                "gapUpPct": cfg["relaxGapUpPct"],
            },
            "legacyFallback": {
                "limitUpChgPct": cfg["limitUpChgPct"],
                "gapUpPct": cfg["legacyGapUpPct"],
            },
            "excludeHalted": True,
        }
        note = (
            f"저변동 안정형 — 당일 등락률 +{cfg['minChgPct']:.1f}~+{cfg['maxChgPct']:.1f}%·"
            f"고저 변동폭 {cfg['maxRangePct']:.1f}% 이하·시가 갭 +{cfg['gapUpPct']:.1f}% 이하 종목만 노출합니다. "
            f"통과 종목이 3개 미만이면 1차 완화(+{cfg['relaxMinChgPct']:.1f}~+{cfg['relaxMaxChgPct']:.1f}%·"
            f"변동폭 {cfg['relaxMaxRangePct']:.1f}% 이하·갭 +{cfg['relaxGapUpPct']:.1f}% 이하) → "
            f"기존 필터(상승제한 +{cfg['limitUpChgPct']:.0f}%·시가 갭 +{cfg['legacyGapUpPct']:.0f}%) 순으로 자동 폴백합니다. "
            "상승제한(+29% 이상)·거래정지·무효 시세는 모든 단계에서 제외합니다."
        )
    else:
        rules = {"chaseOpenChgPct": RADAR_BUY_FILTER["coin"]["chaseOpenChgPct"], "minValue": None}
        note = "09:00 시가 대비 +30% 이상 이미 수직 상승한 종목은 추격 매수 방지로 제외합니다. (거래대금 하한 필터 없음)"
    meta = {
        "applied": True,
        "mode": "day",
        "filteredCounts": counts,
        "rules": rules,
        "note": note,
    }
    if kind == "kr" and stage_info:
        meta["stage"] = stage_info.get("stage")
        meta["stageLabel"] = stage_info.get("label")
        meta["stageCounts"] = dict(stage_info.get("stageCounts") or {})
        meta["fallback"] = stage_info.get("stage") != "strict"
    return meta


def _radar_pick_score(kind, mode, r, sorted_vals):
    """TOP 3 정렬 점수 — 국내주식 당일(day)은 저변동 안정형 점수, 그 외(코인·close)는 기존 점수."""
    if kind == "kr" and mode != "close":
        return _radar_stable_score(kind, r, sorted_vals)
    return _radar_score(kind, mode, r, sorted_vals)



def _radar_pick_items(kind, mode, rows, universe_label, market_name):
    if not rows:
        return []
    all_rows = rows
    sorted_vals = sorted(r["value"] for r in all_rows)
    rows, _filter_counts = _radar_filter_rows(kind, mode, all_rows)
    if not rows:
        return []
    if kind == "coin":
        if mode == "close":
            steps = [(1e9, 88), (3e8, 82), (1e8, 70), (0, 0)]
        else:
            steps = [(3e9, 1.0), (1e9, 0.6), (3e8, 0.3), (0, 0)]
    else:
        if mode == "close":
            steps = [(1e9, 88), (3e8, 82), (1e8, 70), (0, 0)]
        else:
            steps = [(3e9, 0.8), (1e9, 0.5), (3e8, 0.2), (0, 0)]
    cand = []
    for min_val, thr in steps:
        if mode == "close":
            cand = [r for r in rows if r["chg"] > 0 and r["value"] >= min_val and r["pos"] >= thr]
        else:
            cand = [r for r in rows if r["chg"] > 0 and r["value"] >= min_val and r["rng"] >= thr]
        if len(cand) >= 6 or thr == 0:
            break
    if not cand:
        return []
    picked = sorted(cand, key=lambda r: _radar_pick_score(kind, mode, r, sorted_vals), reverse=True)[:3]
    return [
        _radar_make_item(kind, mode, r, all_rows, sorted_vals, i, universe_label, market_name)
        for i, r in enumerate(picked, 1)
    ]


def _radar_make_item(kind, mode, r, all_rows, sorted_vals, rank, universe_label, market_name):
    """원본 row → 카드용 item dict (기존 _radar_pick_items 응답 형태 그대로)."""
    vol_rank = 1 + sum(1 for x in all_rows if x["value"] > r["value"])
    vol_pct = max(1, min(100, int(round(vol_rank / float(len(all_rows)) * 100))))
    # 포착 기준가 → 최고/현재 상승률: 실제 당일 시가(코인은 09:00 KST 기준) 사용, 없으면 전일종가 폴백
    base = r.get("open") if (r.get("open") and r.get("open") > 0) else None
    base_label = "09:00 기준" if kind == "coin" else "시가 기준"
    if base is None:
        base = r.get("prevClose") if (r.get("prevClose") and r.get("prevClose") > 0) else None
        base_label = "전일종가 기준" if base is not None else "포착가 없음"
    gain_now_pct = round((r["price"] - base) / base * 100.0, 2) if base else None
    gain_peak_pct = round((r["high"] - base) / base * 100.0, 2) if base else None
    item = {
        "rank": rank,
        "code": r["code"],
        "name": r["name"],
        "market": r.get("marketName") or market_name,
        "price": round(r["price"], 4),
        "priceText": _radar_price_text(r["price"]),
        "highText": _radar_price_text(r["high"]),
        "lowText": _radar_price_text(r["low"]),
        "chgPct": round(r["chg"], 2),
        "openChgPct": round(r["ochg"], 2),
        "rangePct": round(r["rng"], 2),
        "posPct": round(r["pos"], 1),
        "value": r["value"],
        "valueText": _radar_eok(r["value"]),
        "volPct": vol_pct,
        "score": round(_radar_pick_score(kind, mode, r, sorted_vals), 4),
        "_vp": round(_radar_asc_pct(sorted_vals, r["value"]), 4),
        "basePrice": round(base, 4) if base else None,
        "basePriceText": _radar_price_text(base) if base else "-",
        "baseLabel": base_label,
        "gainNowPct": gain_now_pct,
        "gainPeakPct": gain_peak_pct,
        "peakPrice": round(r["high"], 4),
        "peakPriceText": _radar_price_text(r["high"]),
    }
    # 포착 기준가 기준 상단 목표 구간(+) / 손절 참고선(-5%) 실제 가격 계산 (수익비 = |목표%| / |손절 참고선%|)
    plan = RADAR_PLAN.get(kind) or RADAR_PLAN["coin"]
    item["targetPct"] = plan["targetPct"]
    item["lowerPct"] = plan["lowerPct"]
    item["rrRatio"] = plan["rrRatio"]
    if base:
        t_price = base * (1.0 + plan["targetPct"] / 100.0)
        l_price = base * (1.0 + plan["lowerPct"] / 100.0)
        item["targetPrice"] = round(t_price, 4)
        item["targetPriceText"] = _radar_price_text(t_price)
        item["lowerPrice"] = round(l_price, 4)
        item["lowerPriceText"] = _radar_price_text(l_price)
    else:
        item["targetPrice"] = None
        item["targetPriceText"] = "-"
        item["lowerPrice"] = None
        item["lowerPriceText"] = "-"
    # 통일 표기 필드 — 실제 당일 고가(r['high'] / peakPrice) 기준 장중 최고 도달 · 손절 참고선 -5%
    item.update(_radar_stop_ref_fields(base))
    item["entryPrice"] = round(base, 4) if base else None
    item["entryPriceText"] = _radar_price_text(base) if base else "-"
    item["maxReachPct"] = gain_peak_pct
    item["maxReachText"] = _radar_reach_text(gain_peak_pct)
    item["why"] = _radar_why_lines(kind, item, universe_label)
    return item


def _radar_build_stable_preview(kind, mode, rows, universe_label, market_name, existing_items):
    """마스터 전용 안정형 테스트 미리보기 — 안정형 점수순 상위 3종목."""
    if not rows:
        return None
    sorted_vals = sorted(r["value"] for r in rows)
    passed, _filter_counts = _radar_filter_rows(kind, mode, rows)
    pool = [
        r for r in passed
        if (r.get("chg") or 0.0) > 0 and (r.get("value") or 0.0) > 0 and (r.get("price") or 0.0) > 0
    ]
    scored = []
    for r in pool:
        s = _radar_stable_score(kind, r, sorted_vals)
        scored.append((r, s))
    # 안정형 점수순 정렬 (종목 등급 표기 제거 — 2026-12-24)
    scored.sort(key=lambda t: -t[1])
    top3 = []
    for i, (r, s) in enumerate(scored[:3], 1):
        it = _radar_make_item(kind, mode, r, rows, sorted_vals, i, universe_label, market_name)
        it.pop("_vp", None)
        it["stableScore"] = round(s, 4)
        top3.append(it)
    return {
        "profile": "stable",
        "label": RADAR_STABLE_PROFILE_LABEL,
        "poolSize": len(scored),
        "top3": top3,
    }


def _build_coin_radar(mode):
    now = datetime.now(KST)
    headers = {"User-Agent": "Mozilla/5.0 (GSI-ProDesk master radar)", "Accept": "application/json"}
    with RADAR_CACHE_LOCK:
        name_cache = RADAR_CACHE.get("upbit_names")
    name_map = name_cache["map"] if name_cache and (time.time() - name_cache["ts"] < 3600) else None
    if name_map is None:
        mr = requests.get("https://api.upbit.com/v1/market/all", headers=headers, timeout=(2.5, 5))
        mr.raise_for_status()
        mk = mr.json()
        name_map = {m["market"]: (m.get("korean_name") or m["market"]) for m in mk if str(m.get("market", "")).startswith("KRW-")}
        if not name_map:
            raise ValueError("upbit market/all empty")
        with RADAR_CACHE_LOCK:
            RADAR_CACHE["upbit_names"] = {"ts": time.time(), "map": name_map}
    tr = requests.get("https://api.upbit.com/v1/ticker/all?quote_currencies=KRW", headers=headers, timeout=(2.5, 7))
    tr.raise_for_status()
    raw = tr.json()
    rows = []
    pre_counts = {}
    for t in raw:
        mkt = str(t.get("market") or "")
        if not mkt.startswith("KRW-") or mkt not in name_map:
            continue
        if mkt.split("-", 1)[1] in RADAR_STABLE_CODES:
            continue
        price = _radar_num(t.get("trade_price"))
        high = _radar_num(t.get("high_price"))
        low = _radar_num(t.get("low_price"))
        op = _radar_num(t.get("opening_price"))
        prev_close = _radar_num(t.get("prev_closing_price"))
        val = _radar_num(t.get("acc_trade_price_24h"))
        if not price or price <= 0 or not high or not low or not val or val <= 0:
            pre_counts["invalid"] = pre_counts.get("invalid", 0) + 1
            continue
        chg = (_radar_num(t.get("signed_change_rate")) or 0.0) * 100.0
        rng = ((high - low) / low * 100.0) if (low > 0 and high > low) else 0.0
        pos = (price / high * 100.0) if high > 0 else 0.0
        ochg = ((price - op) / op * 100.0) if (op and op > 0) else chg
        rows.append({
            "code": mkt,
            "name": name_map[mkt],
            "marketName": "업비트 KRW",
            "price": price,
            "high": high,
            "low": low,
            "value": val,
            "chg": chg,
            "rng": max(0.0, rng),
            "pos": max(0.0, min(100.0, pos)),
            "ochg": ochg,
            "open": op,
            "prevClose": prev_close,
            "halted": False,
            "ts": _radar_num(t.get("timestamp")) or 0,
        })
    if not rows:
        raise ValueError("upbit ticker empty")
    _filtered_rows, _pick_counts = _radar_filter_rows("coin", mode, rows)
    filter_counts = dict(pre_counts)
    for _k, _v in _pick_counts.items():
        filter_counts[_k] = filter_counts.get(_k, 0) + _v
    items = _radar_pick_items("coin", mode, rows, f"KRW 마켓 {len(rows)}종목", "업비트 KRW")
    stable_preview = _radar_build_stable_preview("coin", mode, rows, f"KRW 마켓 {len(rows)}종목", "업비트 KRW", items)
    latest_ms = max(r["ts"] for r in rows)
    data_time = _radar_kst_str(datetime.fromtimestamp(latest_ms / 1000.0, KST)) if latest_ms else _radar_kst_str(now)
    return {
        "ok": True,
        "kind": "coin",
        "mode": mode,
        "modeLabel": RADAR_MODE_LABEL.get(mode, mode),
        "liveAvailable": True,
        "live": True,
        "source": "업비트 공개 API (Upbit)",
        "sourceShort": "UPBIT",
        "marketStatus": "24시간 거래",
        "dataTimeKst": data_time,
        "fetchedAtKst": _radar_kst_str(now),
        "fetchedAtIso": now.isoformat(timespec="seconds"),
        "cached": False,
        "notice": "",
        "universe": len(rows),
        "items": items,
        "filteredCounts": filter_counts,
        "buyableFilter": _radar_buyable_filter_meta("coin", mode, filter_counts),
        "disclaimer": RADAR_DISCLAIMER,
        "_stablePreviewInternal": stable_preview,
    }


def _build_kr_radar(mode):
    now = datetime.now(KST)
    headers = {
        "User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
        "Referer": "https://m.stock.naver.com/",
        "Accept": "application/json",
    }
    tmo = (2.5, 4.0)
    codes = {}
    src_ok = 0
    for sosok, mkt_name in ((0, "KOSPI"), (1, "KOSDAQ")):
        try:
            r = requests.get(
                f"https://m.stock.naver.com/api/json/sise/siseListJson.nhn?menu=quant&sosok={sosok}&pageSize=30&page=1",
                headers=headers, timeout=tmo,
            )
            r.raise_for_status()
            for it in (r.json().get("result") or {}).get("itemList") or []:
                if it.get("etf") or it.get("etn"):
                    continue
                nm = str(it.get("nm") or "")
                cd = str(it.get("cd") or "")
                if not re.match(r"^[0-9A-Z]{6}$", cd) or re.search(r"(우|우B|우C|우\d?)$", nm):
                    continue
                codes.setdefault(cd, {"name": nm, "market": mkt_name})
            src_ok += 1
        except Exception:
            pass
    for mkt_name in ("KOSPI", "KOSDAQ"):
        try:
            r = requests.get(
                f"https://m.stock.naver.com/api/stocks/up/{mkt_name}?page=1&pageSize=25",
                headers=headers, timeout=tmo,
            )
            r.raise_for_status()
            for it in r.json().get("stocks") or []:
                if it.get("stockEndType") != "stock":
                    continue
                nm = str(it.get("stockName") or "")
                cd = str(it.get("itemCode") or "")
                if not re.match(r"^[0-9A-Z]{6}$", cd) or re.search(r"(우|우B|우C|우\d?)$", nm):
                    continue
                codes.setdefault(cd, {"name": nm, "market": mkt_name})
            src_ok += 1
        except Exception:
            pass
    for mkt_name in ("KOSPI", "KOSDAQ"):
        try:
            r = requests.get(
                f"https://m.stock.naver.com/api/stocks/marketValue/{mkt_name}?page=1&pageSize=15",
                headers=headers, timeout=tmo,
            )
            r.raise_for_status()
            for it in r.json().get("stocks") or []:
                if it.get("stockEndType") != "stock":
                    continue
                nm = str(it.get("stockName") or "")
                cd = str(it.get("itemCode") or "")
                if not re.match(r"^[0-9A-Z]{6}$", cd) or re.search(r"(우|우B|우C|우\d?)$", nm):
                    continue
                codes.setdefault(cd, {"name": nm, "market": mkt_name})
            src_ok += 1
        except Exception:
            pass
    if src_ok == 0 or not codes:
        raise RuntimeError("naver ranking sources unavailable")
    code_list = list(codes.keys())[:150]
    datas = []
    poll_ok = 0
    for i in range(0, len(code_list), 60):
        chunk = code_list[i:i + 60]
        try:
            r = requests.get(
                "https://polling.finance.naver.com/api/realtime/domestic/stock/" + ",".join(chunk),
                headers=headers, timeout=(2.5, 6.0),
            )
            r.raise_for_status()
            datas.extend(r.json().get("datas") or [])
            poll_ok += 1
        except Exception:
            pass
    if poll_ok == 0 or not datas:
        raise RuntimeError("naver polling unavailable")
    rows = []
    open_seen = False
    pre_counts = {}
    for d in datas:
        code = str(d.get("itemCode") or "")
        name = str(d.get("stockName") or (codes.get(code) or {}).get("name") or code)
        price = _radar_num(d.get("closePriceRaw"))
        high = _radar_num(d.get("highPriceRaw"))
        low = _radar_num(d.get("lowPriceRaw"))
        op = _radar_num(d.get("openPriceRaw"))
        val = _radar_num(d.get("accumulatedTradingValueRaw"))
        chg = _radar_num(d.get("fluctuationsRatioRaw"))
        cpr = _radar_num(d.get("compareToPreviousClosePriceRaw"))
        prev_close = (price - cpr) if (price is not None and cpr is not None) else None
        stop_type = d.get("tradeStopType") if isinstance(d.get("tradeStopType"), dict) else {}
        stop = stop_type.get("name")
        if not price or price <= 0 or not high or not low or not val or val <= 0 or chg is None:
            pre_counts["invalid"] = pre_counts.get("invalid", 0) + 1
            continue
        if stop and stop != "TRADING":
            pre_counts["halted"] = pre_counts.get("halted", 0) + 1
            continue
        if str(d.get("marketStatus") or "") == "OPEN":
            open_seen = True
        ex = ((d.get("stockExchangeType") if isinstance(d.get("stockExchangeType"), dict) else {}) or {}).get("code") or ""
        mkt_name = "KOSPI" if ex == "KS" else ("KOSDAQ" if ex == "KQ" else (codes.get(code) or {}).get("market", "KRX"))
        rng = ((high - low) / low * 100.0) if (low > 0 and high > low) else 0.0
        pos = (price / high * 100.0) if high > 0 else 0.0
        ochg = ((price - op) / op * 100.0) if (op and op > 0) else chg
        gap = ((op - prev_close) / prev_close * 100.0) if (op and op > 0 and prev_close and prev_close > 0) else None
        rows.append({
            "code": code,
            "name": name,
            "marketName": mkt_name,
            "price": price,
            "high": high,
            "low": low,
            "value": val,
            "chg": chg,
            "rng": max(0.0, rng),
            "pos": max(0.0, min(100.0, pos)),
            "ochg": ochg,
            "open": op if (op and op > 0) else None,
            "prevClose": prev_close if (prev_close and prev_close > 0) else None,
            "gap": gap,
            "halted": False,
        })
    if not rows:
        raise RuntimeError("naver polling rows empty")
    if open_seen:
        market_status = "장중"
    elif now.strftime("%H%M") < "0900":
        market_status = "장전"
    else:
        market_status = "장마감"
    kr_stage_info = None
    kr_notice = ""
    if mode == "close":
        _filtered_rows, _pick_counts = _radar_filter_rows("kr", mode, rows)
    else:
        # 국내주식(day) 저변동 안정형 3단계 폴백 필터 — 각 단계 통과 수를 응답에 그대로 기록
        _kr_detail = _radar_kr_filter_detail(rows)
        _filtered_rows = _kr_detail["rows"]
        _pick_counts = _kr_detail["counts"]
        kr_stage_info, kr_notice = _radar_kr_stage_meta(_kr_detail)
    filter_counts = dict(pre_counts)
    for _k, _v in _pick_counts.items():
        filter_counts[_k] = filter_counts.get(_k, 0) + _v
    items = _radar_pick_items("kr", mode, rows, f"KOSPI·KOSDAQ {len(rows)}종목", "KRX")
    stable_preview = _radar_build_stable_preview("kr", mode, rows, f"KOSPI·KOSDAQ {len(rows)}종목", "KRX", items)
    payload = {
        "ok": True,
        "kind": "kr",
        "mode": mode,
        "modeLabel": RADAR_MODE_LABEL.get(mode, mode),
        "liveAvailable": True,
        "live": True,
        "source": "네이버 금융 실시간 시세 (Naver Finance)",
        "sourceShort": "NAVER",
        "marketStatus": market_status,
        "dataTimeKst": _radar_kst_str(now),
        "fetchedAtKst": _radar_kst_str(now),
        "fetchedAtIso": now.isoformat(timespec="seconds"),
        "cached": False,
        "notice": kr_notice,
        "universe": len(rows),
        "items": items,
        "filteredCounts": filter_counts,
        "buyableFilter": _radar_buyable_filter_meta("kr", mode, filter_counts, stage_info=kr_stage_info),
        "disclaimer": RADAR_DISCLAIMER,
        "_stablePreviewInternal": stable_preview,
    }
    if kr_stage_info:
        payload["filterStage"] = {
            "stage": kr_stage_info["stage"],
            "label": kr_stage_info["label"],
            "fallback": kr_stage_info["stage"] != "strict",
            "stageCounts": dict(kr_stage_info["stageCounts"]),
        }
    return payload


def _radar_pick_date(dt=None):
    return (dt or datetime.now(KST)).strftime("%Y-%m-%d")


def _radar_valid_date(v):
    v = str(v or "").strip()
    if not re.match(r"^\d{4}-\d{2}-\d{2}$", v):
        return None
    try:
        datetime.strptime(v, "%Y-%m-%d")
        return v
    except Exception:
        return None


def _radar_locked_picks_row(kind, pick_date=None):
    conn = get_db()
    try:
        return conn.execute(
            "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=?",
            (pick_date or _radar_pick_date(), kind),
        ).fetchone()
    finally:
        conn.close()


def _radar_attach_locked(payload, kind):
    """레이더 응답(live day)에 오늘 고정 픽 메타데이터를 붙인다(마스터·직원·고객·프리뷰 공통).
    이어서 _apply_locked_picks 가 items·lockedItems 를 고정 픽 하나로 통일한다."""
    try:
        if not payload or not payload.get("liveAvailable") or payload.get("mode") != "day":
            return payload
        row = _radar_locked_picks_row(kind)
        if not row:
            payload["lockedToday"] = False
            return payload
        payload["lockedToday"] = True
        payload["lockedAtKst"] = row["picked_at_kst"]
        payload["lockedItems"] = [_radar_normalize_locked_item(it, kind) for it in json.loads(row["items_json"] or "[]")]
        payload["lockedMaxPct"] = round(max([_radar_num(it.get("max_pct")) or 0.0 for it in payload["lockedItems"]] or [0.0]), 2)
    except Exception:
        pass
    return payload


def _radar_finish(payload, kind, attach_locked, customer_vip, master=False, include_stable=False, customer_view=False):
    # 캐시 원본을 절대 변형하지 않도록 방어적 복사 후 마스터 전용 필드를 붙인다.
    payload = copy.deepcopy(payload)
    if attach_locked:
        payload = _radar_attach_locked(payload, kind)
    # 고정된 날(day·오늘 고정 픽 존재)에는 라이브 재스캔 items 대신 고정 픽 하나로 위 배지·요약·분산 예시·상세 카드 통일
    # (stablePreview 는 이 시점에 이미 별도 키로 분리돼 있어 안정형 테스트 토글은 라이브 스캔 top3 그대로 유지된다)
    if payload.get("lockedToday"):
        payload = _apply_locked_picks(payload, kind)
    # 내부용 안정형 미리보기·vp는 원본 응답에서 항상 분리
    sp = payload.pop("_stablePreviewInternal", None)
    # 종목 등급(entryGrade) 표기는 2026-12-24 캡틴 지시로 제거 — 내부 수치(_vp)만 분리한다.
    for it in payload.get("items") or []:
        it.pop("_vp", None)
        it.pop("entryGrade", None)
    # stablePreview(안정형 테스트 토글 데이터)는 마스터·직원·프리뷰에만 (고객 비노출)
    if (master or include_stable) and sp is not None:
        payload["stablePreview"] = sp
    else:
        payload.pop("stablePreview", None)
    if customer_vip is False:
        payload = _radar_mask_for_non_vip(payload)
    return payload


def _radar_respond(kind, master=False, attach_locked=None, customer_vip=None, include_stable=None, customer_view=False):
    if attach_locked is None:
        attach_locked = master
    if include_stable is None:
        include_stable = master
    mode = request.args.get("mode", "day")
    if mode not in ("day", "close"):
        mode = "day"
    force = request.args.get("refresh", "") == "1"
    now_ts = time.time()
    key = f"{kind}:{mode}"
    with RADAR_CACHE_LOCK:
        cached = RADAR_CACHE.get(key)
    if cached:
        age = now_ts - cached["ts"]
        ttl = RADAR_TTL[kind] if cached["payload"].get("liveAvailable") else RADAR_FAIL_TTL
        if age < ttl and not (force and age >= RADAR_FORCE_MIN_GAP):
            payload = dict(cached["payload"])
            payload["cached"] = True
            payload = _radar_finish(payload, kind, attach_locked, customer_vip, master=master, include_stable=include_stable, customer_view=customer_view)
            return jsonify(payload)
    now = datetime.now(KST)
    try:
        payload = _build_coin_radar(mode) if kind == "coin" else _build_kr_radar(mode)
    except Exception as e:
        app.logger.warning("master radar %s fetch failed: %s", kind, str(e)[:200])
        if cached and cached["payload"].get("liveAvailable"):
            payload = dict(cached["payload"])
            payload["cached"] = True
            payload["stale"] = True
            payload["notice"] = "일시적으로 새 시세를 받지 못해 직전 조회 데이터를 표시합니다. (" + str(payload.get("fetchedAtKst", "")) + " 조회)"
            payload = _radar_finish(payload, kind, attach_locked, customer_vip, master=master, include_stable=include_stable, customer_view=customer_view)
            return jsonify(payload)
        notice = (
            "국내주식 실시간 시세를 현재 서버에서 불러오지 못했습니다. KIS API 키 연동 시 실시간 전환됩니다. (가짜 예시 데이터로 표시하지 않습니다)"
            if kind == "kr"
            else "업비트 공개 API 응답을 불러오지 못했습니다. 잠시 후 다시 새로고침해 주세요."
        )
        payload = _radar_fail_payload(kind, mode, notice, now)
    with RADAR_CACHE_LOCK:
        RADAR_CACHE[key] = {"ts": time.time(), "payload": payload}
    payload = _radar_finish(payload, kind, attach_locked, customer_vip, master=master, include_stable=include_stable, customer_view=customer_view)
    return jsonify(payload)


@app.get("/api/radar/coin")
def public_radar_coin():
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    is_customer = role == "customer"
    is_vip = True if not is_customer else bool(auth.get("vip"))
    return _radar_respond(
        "coin", attach_locked=True, customer_vip=is_vip,
        include_stable=(role in ("master", "staff")), customer_view=is_customer,
        master=(role == "master"),
    )


@app.get("/api/radar/kr")
def public_radar_kr():
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    is_customer = role == "customer"
    is_vip = True if not is_customer else bool(auth.get("vip"))
    return _radar_respond(
        "kr", attach_locked=True, customer_vip=is_vip,
        include_stable=(role in ("master", "staff")), customer_view=is_customer,
        master=(role == "master"),
    )


@app.get("/api/master/radar/coin")
def master_radar_coin():
    denied = _radar_guard()
    if denied:
        return denied
    return _radar_respond("coin", master=True)


@app.get("/api/master/radar/kr")
def master_radar_kr():
    denied = _radar_guard()
    if denied:
        return denied
    return _radar_respond("kr", master=True)


# ===========================================================================
# MASTER-ONLY DAILY FROZEN PICKS (하루 1회 고정 스냅샷 — 이후 재스캔 교체 없음)
# - _radar_guard() 401 전용. 직원·고객·프리뷰 비노출.
# - radar_daily_picks 테이블: (pick_date, market) UNIQUE
# - POST /api/master/radar/picks/lock : 지금 이 시점 현재가를 포착 기준가(refPrice)로 고정
# - GET  /api/master/radar/picks/today: 오늘 고정 픽 + 현재가·수익률·상태 배지
# ===========================================================================
def _radar_build_locked_items(kind, payload, picked_at_kst):
    plan = RADAR_PLAN.get(kind) or RADAR_PLAN["coin"]
    hm = picked_at_kst[11:16] if len(picked_at_kst) >= 16 else ""
    ref_label = (hm + " 고정") if hm else "고정"
    out = []
    for it in (payload.get("items") or [])[:3]:
        ref = _radar_num(it.get("price"))
        if not ref or ref <= 0:
            continue
        t_price = ref * (1.0 + plan["targetPct"] / 100.0)
        l_price = ref * (1.0 + plan["lowerPct"] / 100.0)
        locked_item = {
            "rank": it.get("rank"),
            "code": it.get("code"),
            "name": it.get("name"),
            "market": it.get("market"),
            "refPrice": round(ref, 4),
            "refPriceText": _radar_price_text(ref),
            "refLabel": ref_label,
            "pickedAtKst": picked_at_kst,
            "entryPrice": round(ref, 4),
            "entryPriceText": _radar_price_text(ref),
            "max_pct": 0.0,
            "maxPct": 0.0,
            "maxReachPct": 0.0,
            "maxReachText": _radar_reach_text(0.0),
            "maxPrice": round(ref, 4),
            "maxPriceText": _radar_price_text(ref),
            "targetPct": plan["targetPct"],
            "lowerPct": plan["lowerPct"],
            "rrRatio": plan["rrRatio"],
            "targetPrice": round(t_price, 4),
            "targetPriceText": _radar_price_text(t_price),
            "lowerPrice": round(l_price, 4),
            "lowerPriceText": _radar_price_text(l_price),
            "chgPct": it.get("chgPct"),
            "openChgPct": it.get("openChgPct"),
            "valueText": it.get("valueText"),
        }
        locked_item.update(_radar_stop_ref_fields(ref))
        out.append(locked_item)
    return out


def _radar_live_prices(kind, codes):
    """고정 종목 코드들의 현재 실시간 가격 조회 (Naver/Upbit). {code: price} 반환."""
    codes = [str(c) for c in (codes or []) if c]
    if not codes:
        return {}
    key = f"prices:{kind}:{','.join(codes)}"
    with RADAR_CACHE_LOCK:
        cached = RADAR_CACHE.get(key)
    if cached and (time.time() - cached["ts"] < 10):
        return dict(cached["map"])
    out = {}
    try:
        if kind == "coin":
            r = requests.get(
                "https://api.upbit.com/v1/ticker?markets=" + ",".join(codes),
                headers={"User-Agent": "Mozilla/5.0 (GSI-ProDesk master radar)", "Accept": "application/json"},
                timeout=(2.5, 5.0),
            )
            r.raise_for_status()
            for t in r.json() or []:
                m = str(t.get("market") or "")
                p = _radar_num(t.get("trade_price"))
                if m and p and p > 0:
                    out[m] = p
        else:
            r = requests.get(
                "https://polling.finance.naver.com/api/realtime/domestic/stock/" + ",".join(codes),
                headers={
                    "User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
                    "Referer": "https://m.stock.naver.com/",
                    "Accept": "application/json",
                },
                timeout=(2.5, 5.0),
            )
            r.raise_for_status()
            for d in r.json().get("datas") or []:
                c = str(d.get("itemCode") or "")
                p = _radar_num(d.get("closePriceRaw"))
                if c and p and p > 0:
                    out[c] = p
    except Exception as e:
        app.logger.warning("radar live price fetch %s failed: %s", kind, str(e)[:200])
    if out:
        with RADAR_CACHE_LOCK:
            RADAR_CACHE[key] = {"ts": time.time(), "map": dict(out)}
    return out


def _radar_live_quotes(kind, codes):
    """고정 종목 코드들의 최신 실시간 시세(현재가·전일대비·당일 고가/저가·거래대금) 조회. {code: dict} 반환."""
    codes = [str(c) for c in (codes or []) if c]
    if not codes:
        return {}
    key = f"quotes:{kind}:{','.join(codes)}"
    with RADAR_CACHE_LOCK:
        cached = RADAR_CACHE.get(key)
    if cached and (time.time() - cached["ts"] < 10):
        return copy.deepcopy(cached["map"])
    out = {}
    try:
        if kind == "coin":
            r = requests.get(
                "https://api.upbit.com/v1/ticker?markets=" + ",".join(codes),
                headers={"User-Agent": "Mozilla/5.0 (GSI-ProDesk master radar)", "Accept": "application/json"},
                timeout=(2.5, 5.0),
            )
            r.raise_for_status()
            for t in r.json() or []:
                m = str(t.get("market") or "")
                p = _radar_num(t.get("trade_price"))
                if not m or not p or p <= 0:
                    continue
                hi = _radar_num(t.get("high_price"))
                lo = _radar_num(t.get("low_price"))
                sr = _radar_num(t.get("signed_change_rate"))
                out[m] = {
                    "price": p,
                    "chgPct": round(sr * 100.0, 2) if sr is not None else None,
                    "high": hi if (hi and hi > 0) else None,
                    "low": lo if (lo and lo > 0) else None,
                    "value": _radar_num(t.get("acc_trade_price_24h")),
                    "open": _radar_num(t.get("opening_price")),
                }
        else:
            r = requests.get(
                "https://polling.finance.naver.com/api/realtime/domestic/stock/" + ",".join(codes),
                headers={
                    "User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
                    "Referer": "https://m.stock.naver.com/",
                    "Accept": "application/json",
                },
                timeout=(2.5, 5.0),
            )
            r.raise_for_status()
            for d in r.json().get("datas") or []:
                c = str(d.get("itemCode") or "")
                p = _radar_num(d.get("closePriceRaw"))
                if not c or not p or p <= 0:
                    continue
                hi = _radar_num(d.get("highPriceRaw"))
                lo = _radar_num(d.get("lowPriceRaw"))
                out[c] = {
                    "price": p,
                    "chgPct": _radar_num(d.get("fluctuationsRatioRaw")),
                    "high": hi if (hi and hi > 0) else None,
                    "low": lo if (lo and lo > 0) else None,
                    "value": _radar_num(d.get("accumulatedTradingValueRaw")),
                    "open": _radar_num(d.get("openPriceRaw")),
                }
    except Exception as e:
        app.logger.warning("radar live quote fetch %s failed: %s", kind, str(e)[:200])
    if out:
        with RADAR_CACHE_LOCK:
            RADAR_CACHE[key] = {"ts": time.time(), "map": copy.deepcopy(out)}
    return out


def _radar_locked_why_lines(kind, it):
    """고정 픽 카드용 '왜 잡혔나' 3줄 — 고정 사실 + 최신 시세 기준 흐름."""
    val_lbl = "24시간 거래대금" if kind == "coin" else "당일 거래대금"
    ref_txt = it.get("refPriceText") or "-"
    lock_lbl = it.get("refLabel") or "고정"
    peak = _radar_num(it.get("gainPeakPct")) or 0.0
    nowp = _radar_num(it.get("gainNowPct"))
    lines = [
        f"① 고정 포착 — {lock_lbl} 당시 현재가 {ref_txt}을 포착가로 고정 (이후 재스캔으로 교체되지 않음)",
    ]
    if nowp is not None:
        lines.append(f"② 포착가 대비 흐름 — 현재 {nowp:+.2f}% · 장중 최고 도달 {peak:+.2f}%")
    else:
        lines.append(f"② 포착가 대비 흐름 — 장중 최고 도달 {peak:+.2f}%")
    rng = _radar_num(it.get("rangePct")) or 0.0
    lines.append(f"③ {val_lbl} — {it.get('valueText') or '-'}원 · 당일 변동폭 {rng:.1f}%")
    return lines


def _radar_locked_display_items(kind, locked_items, picked_at_kst):
    """오늘 고정 픽(lockedItems)을 화면 카드용 item 배열 하나로 통일한다.
    - 현재가·장중 최고 도달·상단 목표 구간·손절 참고선(-5%)은 고정 픽 refPrice 기준 최신 시세로 갱신.
    - 고정 픽이 없는 순위는 절대 라이브 스캔 종목으로 채우지 않는다.
    """
    base_items = [_radar_normalize_locked_item(it, kind) for it in (locked_items or []) if isinstance(it, dict)]
    codes = [str(it.get("code") or "") for it in base_items if it.get("code")]
    quotes = _radar_live_quotes(kind, codes) if codes else {}
    hm_m = re.search(r"(\d{2}:\d{2})", str(picked_at_kst or ""))
    hm = hm_m.group(1) if hm_m else ""
    out = []
    for lit in base_items:
        it = dict(lit)
        # 이전 응답에서 items_json 에 저장된 라이브 스냅샷은 지금 시세로 다시 계산하므로 제거
        for stale_k in ("livePrice", "livePriceText", "returnPct", "returnPctText", "status", "statusCode", "liveAvailable"):
            it.pop(stale_k, None)
        code = str(it.get("code") or "")
        q = quotes.get(code) or {}
        ref = _radar_num(it.get("refPrice"))
        if not ref or ref <= 0:
            ref = _radar_num(it.get("entryPrice"))
        live = _radar_num(q.get("price"))
        has_live = bool(live and live > 0 and ref and ref > 0)
        if not has_live:
            live = ref
        prev_max = _radar_num(it.get("maxPrice"))
        if prev_max is None or prev_max <= 0:
            prev_max = ref
        prev_max_pct = _radar_num(it.get("maxReachPct"))
        if prev_max_pct is None:
            prev_max_pct = _radar_num(it.get("max_pct")) or 0.0
        prev_max_pct = max(0.0, prev_max_pct)
        if has_live and prev_max is not None and live > prev_max:
            prev_max = live
        if has_live and ref and ref > 0 and prev_max:
            max_pct = round(max(prev_max_pct, max(0.0, (prev_max / ref - 1.0) * 100.0)), 2)
            now_pct = round((live / ref - 1.0) * 100.0, 2)
        else:
            max_pct = round(prev_max_pct, 2)
            now_pct = None
        q_high = _radar_num(q.get("high"))
        q_low = _radar_num(q.get("low"))
        high = q_high if (q_high and q_high > 0) else prev_max
        low = q_low if (q_low and q_low > 0) else None
        if high and low and low > 0 and high >= low:
            rng = round((high - low) / low * 100.0, 2)
        else:
            rng = round(_radar_num(it.get("rangePct")) or 0.0, 2)
        chg = _radar_num(q.get("chgPct"))
        if chg is None:
            chg = _radar_num(it.get("chgPct"))
        chg = round(chg, 2) if chg is not None else 0.0
        q_val = _radar_num(q.get("value"))
        val_text = _radar_eok(q_val) if (q_val and q_val > 0) else (it.get("valueText") or "-")
        pos = round(live / high * 100.0, 1) if (live and high and high > 0) else 0.0
        base_lbl = (hm + " 고정") if hm else (it.get("refLabel") or "고정")
        it.update({
            "price": round(live, 4) if live else None,
            "priceText": _radar_price_text(live) if live else "-",
            "basePrice": round(ref, 4) if ref else None,
            "basePriceText": _radar_price_text(ref) if ref else "-",
            "baseLabel": base_lbl,
            "gainNowPct": now_pct,
            "gainPeakPct": max_pct,
            "maxReachPct": max_pct,
            "maxReachText": _radar_reach_text(max_pct),
            "max_pct": max_pct,
            "maxPct": max_pct,
            "maxPrice": round(prev_max, 4) if prev_max else None,
            "maxPriceText": _radar_price_text(prev_max) if prev_max else "-",
            "peakPrice": round(high, 4) if high else None,
            "peakPriceText": _radar_price_text(high) if high else "-",
            "highText": _radar_price_text(high) if high else "-",
            "lowText": _radar_price_text(low) if low else "-",
            "chgPct": chg,
            "openChgPct": round(_radar_num(it.get("openChgPct")) or 0.0, 2),
            "rangePct": rng,
            "posPct": pos,
            "valueText": val_text,
            "market": it.get("market") or ("업비트 KRW" if kind == "coin" else "KRX"),
        })
        it["why"] = _radar_locked_why_lines(kind, it)
        out.append(it)
    return out


def _apply_locked_picks(payload, kind):
    """고정된 날(day·오늘 고정 픽 존재)에는 라이브 재스캔 items 를 쓰지 않고
    고정 픽(lockedItems) 하나만으로 위 배지·요약·3종목 분산 예시·상세 카드를 100% 통일한다.
    - payload['items'] 와 payload['lockedItems'] 가 같은 고정 픽 배열이 된다.
    - 고정 픽이 없는 순위는 절대 다른 라이브 스캔 종목으로 채우지 않는다.
    """
    if not payload or not payload.get("lockedToday"):
        return payload
    locked = payload.get("lockedItems") or []
    unified = _radar_locked_display_items(kind, locked, payload.get("lockedAtKst")) if locked else []
    payload["lockedItems"] = copy.deepcopy(unified)
    payload["items"] = unified
    payload["lockedMaxPct"] = round(max([_radar_num(it.get("maxReachPct")) or 0.0 for it in unified] or [0.0]), 2)
    return payload


def _radar_live_price_map(kind, codes):
    prices = _radar_live_prices(kind, codes)
    missing = [c for c in codes if c not in prices]
    if missing:
        with RADAR_CACHE_LOCK:
            cached = RADAR_CACHE.get(f"{kind}:day")
        if cached and cached["payload"].get("liveAvailable"):
            by_code = {str(it.get("code")): it.get("price") for it in (cached["payload"].get("items") or [])}
            for c in missing:
                p = _radar_num(by_code.get(c))
                if p and p > 0:
                    prices[c] = p
    return prices


def _radar_picks_with_live(kind, row):
    raw_items = json.loads(row["items_json"] or "[]")
    items = [_radar_normalize_locked_item(it, kind) for it in raw_items]
    codes = [str(it.get("code")) for it in items if it.get("code")]
    prices = _radar_live_price_map(kind, codes)
    out = []
    live_any = False
    for it in items:
        it = dict(it)
        code = str(it.get("code") or "")
        ref = _radar_num(it.get("refPrice"))
        live = _radar_num(prices.get(code))
        prev_max_pct = _radar_num(it.get("max_pct")) or 0.0
        prev_max_price = _radar_num(it.get("maxPrice"))
        if prev_max_price is None or prev_max_price <= 0:
            prev_max_price = ref if (ref and ref > 0) else None
        if live is not None and live > 0:
            live_any = True
            it["liveAvailable"] = True
            it["livePrice"] = round(live, 4)
            it["livePriceText"] = _radar_price_text(live)
            ret = ((live / ref) - 1.0) * 100.0 if ref else None
            it["returnPct"] = round(ret, 2) if ret is not None else None
            # 실제 고가(high) 데이터가 없는 고정 픽은 고정 이후 '실제로 관측된 현재가' 최고치로만 max_pct를 갱신한다.
            # (없는 고가를 지어내지 않음 — 관측 최고가가 오를 때만 올라가고 절대 내려가지 않음)
            if prev_max_price is None or live > prev_max_price:
                prev_max_price = live
            if ref and ref > 0 and prev_max_price:
                max_pct = round((prev_max_price / ref - 1.0) * 100.0, 2)
            else:
                max_pct = prev_max_pct
            if max_pct < prev_max_pct:
                max_pct = prev_max_pct
            max_pct = round(max(0.0, max_pct), 2)
            it["max_pct"] = max_pct
            it["maxPct"] = max_pct
            it["maxReachPct"] = max_pct
            it["maxReachText"] = _radar_reach_text(max_pct)
            it["maxPrice"] = round(prev_max_price, 4) if prev_max_price else None
            it["maxPriceText"] = _radar_price_text(prev_max_price) if prev_max_price else "-"
            tgt = _radar_num(it.get("targetPrice"))
            # 하단 상태 판정은 통일된 `손절 참고선 -5%`(stopRefPrice) 기준을 우선 사용한다.
            low = _radar_num(it.get("stopRefPrice"))
            if low is None or low <= 0:
                low = _radar_num(it.get("lowerPrice"))
            if tgt and live >= tgt:
                it["status"] = "목표 도달"
                it["statusCode"] = "target"
            elif low and live <= low:
                it["status"] = "관리선 이탈"
                it["statusCode"] = "lower"
            else:
                it["status"] = "진행중"
                it["statusCode"] = "active"
        else:
            it["liveAvailable"] = False
            it["livePrice"] = None
            it["livePriceText"] = "-"
            it["returnPct"] = None
            it["status"] = "진행중"
            it["statusCode"] = "active"
        rp = it.get("returnPct")
        it["returnPctText"] = (("{:+.2f}%".format(rp)) if isinstance(rp, (int, float)) else "-")
        out.append(it)
    row_max = round(max([_radar_num(it.get("max_pct")) or 0.0 for it in out] or [0.0]), 2)
    # 최고 도달률(max_pct)이 갱신되거나 아직 max_pct 필드가 없는 예전 행이면 radar_daily_picks.items_json 에 저장한다.
    try:
        raw_max = round(max([_radar_num(x.get("max_pct")) or 0.0 for x in raw_items] or [0.0]), 2)
        needs_update = any("max_pct" not in x for x in raw_items) or (row_max > raw_max + 1e-9)
        if needs_update:
            conn = get_db()
            try:
                conn.execute(
                    "UPDATE radar_daily_picks SET items_json=? WHERE pick_date=? AND market=?",
                    (json.dumps(out, ensure_ascii=False), row["pick_date"], row["market"]),
                )
                conn.commit()
            finally:
                conn.close()
    except Exception:
        pass
    # 성적표 실제 기록 자동 적재 (오늘 고정 픽을 실시간 조회할 때마다 실제 분봉 기준으로 갱신·스로틀 55초)
    try:
        if str(row["pick_date"]) == _radar_pick_date():
            _scorecard_auto_sync_today(kind, row["pick_date"])
    except Exception as e:
        app.logger.warning("scorecard auto sync today hook failed: %s", str(e)[:160])
    return out, live_any


def _radar_picks_meta(items):
    """고정 픽 응답 상단에 붙는 통일 표기 메타(최고 도달·손절 참고선·면책)."""
    row_max = round(max([_radar_num(it.get("max_pct")) or _radar_num(it.get("maxReachPct")) or 0.0 for it in (items or [])] or [0.0]), 2)
    return {
        "maxPct": row_max,
        "maxReachText": _radar_reach_text(row_max),
        "stopRefPct": RADAR_STOP_REF_PCT,
        "stopRefLabel": RADAR_STOP_REF_LABEL,
        "disclaimerLine": RADAR_DISCLAIMER_LINE,
    }


@app.post("/api/master/radar/picks/lock")
def master_radar_picks_lock():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    kind = str(data.get("market") or "").strip().lower()
    if kind not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    force_raw = data.get("force")
    if isinstance(force_raw, str):
        force = force_raw.strip().lower() in ("1", "true", "yes", "on")
    else:
        force = bool(force_raw)
    now = datetime.now(KST)
    raw_date = data.get("date")
    if raw_date:
        pick_date = _radar_valid_date(raw_date)
        if not pick_date:
            return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    else:
        pick_date = _radar_pick_date(now)

    conn = get_db()
    try:
        row = conn.execute(
            "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=?", (pick_date, kind)
        ).fetchone()
    finally:
        conn.close()
    if row and not force:
        items = [_radar_normalize_locked_item(it) for it in json.loads(row["items_json"] or "[]")]
        return jsonify(
            ok=True, locked=True, alreadyLocked=True, date=pick_date, market=kind,
            pickedAtKst=row["picked_at_kst"], items=items, count=len(items),
            **_radar_picks_meta(items),
        )

    # 지금 이 시점의 실시간 매수 가능 TOP 3를 현재가 그대로 고정
    try:
        payload = _build_coin_radar("day") if kind == "coin" else _build_kr_radar("day")
    except Exception as e:
        app.logger.warning("radar picks lock %s fetch failed: %s", kind, str(e)[:200])
        with RADAR_CACHE_LOCK:
            cached = RADAR_CACHE.get(f"{kind}:day")
        if cached and cached["payload"].get("liveAvailable") and (cached["payload"].get("items") or []):
            payload = dict(cached["payload"])
            payload["stale"] = True
        else:
            return jsonify(ok=False, error="실시간 시세를 불러오지 못해 포착가를 고정하지 못했습니다."), 502
    if not payload.get("liveAvailable") or not (payload.get("items") or []):
        return jsonify(
            ok=False, locked=False, date=pick_date, market=kind, items=[],
            error="지금 조건에 잡히는 매수 가능 종목이 없어 포착가를 고정하지 않았습니다.",
        ), 200
    picked_at = _radar_kst_str(now)
    items = _radar_build_locked_items(kind, payload, picked_at)
    if not items:
        return jsonify(ok=False, locked=False, date=pick_date, market=kind, items=[], error="고정 가능한 종목이 없습니다."), 200
    items_json = json.dumps(items, ensure_ascii=False)
    conn = get_db()
    try:
        if row:
            conn.execute(
                "UPDATE radar_daily_picks SET picked_at_kst=?, items_json=? WHERE pick_date=? AND market=?",
                (picked_at, items_json, pick_date, kind),
            )
        else:
            conn.execute(
                "INSERT INTO radar_daily_picks (pick_date, market, picked_at_kst, items_json) VALUES (?,?,?,?)",
                (pick_date, kind, picked_at, items_json),
            )
        conn.commit()
    finally:
        conn.close()
    # 성적표 실제 기록 자동 적재(오늘 고정 행 + 최근 미확정 마감 재계산) — 백그라운드 실행
    try:
        _scorecard_auto_sync_after_lock(kind, pick_date)
    except Exception as e:
        app.logger.warning("scorecard auto sync after lock hook failed: %s", str(e)[:160])
    return jsonify(
        ok=True, locked=True, alreadyLocked=False, date=pick_date, market=kind,
        pickedAtKst=picked_at, items=items, count=len(items),
        filteredCounts=payload.get("filteredCounts") or {},
        buyableFilter=payload.get("buyableFilter") or {},
        **_radar_picks_meta(items),
    )


@app.get("/api/master/radar/picks/today")
def master_radar_picks_today():
    denied = _radar_guard()
    if denied:
        return denied
    kind = str(request.args.get("market") or "").strip().lower()
    if kind not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    raw_date = request.args.get("date")
    if raw_date:
        pick_date = _radar_valid_date(raw_date)
        if not pick_date:
            return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    else:
        pick_date = _radar_pick_date()
    row = _radar_locked_picks_row(kind, pick_date)
    if not row:
        return jsonify(ok=True, locked=False, date=pick_date, market=kind, items=[], count=0, **_radar_picks_meta([]))
    items, live_any = _radar_picks_with_live(kind, row)
    return jsonify(
        ok=True, locked=True, date=pick_date, market=kind,
        pickedAtKst=row["picked_at_kst"], items=items, count=len(items),
        liveAvailable=bool(live_any),
        **_radar_picks_meta(items),
    )


# ---------------------------------------------------------------------------
# MASTER-ONLY 고정 픽 정리(휴장일 등 잘못 고정된 날짜분만 삭제 · 2026-12-25)
# - _radar_guard() 401 전용. UI 변경 없음(운영 정리용 API).
# - GET  /api/master/radar/picks/by-date?date=YYYY-MM-DD[&market=kr|coin] : 날짜별 고정 픽 원본 목록(실시간 조회 없음)
# - POST /api/master/radar/picks/delete  {date, market?, dryRun?}         : 해당 날짜(및 시장) 고정 픽 행 삭제
#   date 필수 — 지정한 날짜의 radar_daily_picks 만 대상으로 한다. 다른 날짜는 절대 건드리지 않음.
# ---------------------------------------------------------------------------
def _radar_pick_summary(it):
    if not isinstance(it, dict):
        return {}
    return {
        "rank": it.get("rank"),
        "name": it.get("name"),
        "code": it.get("code"),
        "refPriceText": it.get("refPriceText"),
    }


def _radar_picks_rows_payload(rows):
    out = []
    for r in rows:
        try:
            raw_items = json.loads(r["items_json"] or "[]")
        except Exception:
            raw_items = []
        out.append({
            "date": r["pick_date"],
            "market": r["market"],
            "pickedAtKst": r["picked_at_kst"],
            "count": len(raw_items),
            "picks": [_radar_pick_summary(it) for it in raw_items[:3]],
            "itemNames": [str(it.get("name") or "") for it in raw_items[:3] if isinstance(it, dict)],
        })
    return out


@app.get("/api/master/radar/picks/by-date")
def master_radar_picks_by_date():
    denied = _radar_guard()
    if denied:
        return denied
    pick_date = _radar_valid_date(request.args.get("date"))
    if not pick_date:
        return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    market = str(request.args.get("market") or "").strip().lower()
    if market and market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    conn = get_db()
    try:
        if market:
            rows = conn.execute(
                "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=? ORDER BY market", (pick_date, market)
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT * FROM radar_daily_picks WHERE pick_date=? ORDER BY market", (pick_date,)
            ).fetchall()
    finally:
        conn.close()
    items = _radar_picks_rows_payload(rows)
    return jsonify(ok=True, date=pick_date, market=(market or "all"), total=len(items), items=items)


@app.post("/api/master/radar/picks/delete")
def master_radar_picks_delete():
    """날짜(YYYY-MM-DD) 고정 픽 삭제 — 마스터 전용.
    body: {date(필수), market?(kr|coin · 미지정 시 해당 날짜 전 시장), dryRun?}
    - radar_daily_picks 에서 pick_date == date 인 행만 삭제한다.
    - dryRun: true 면 삭제하지 않고 대상 목록만 반환.
    """
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    pick_date = _radar_valid_date(data.get("date"))
    if not pick_date:
        return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    market = str(data.get("market") or "").strip().lower()
    if market and market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    dry_raw = data.get("dryRun")
    if isinstance(dry_raw, str):
        dry_run = dry_raw.strip().lower() in ("1", "true", "yes", "on")
    else:
        dry_run = bool(dry_raw)
    conn = get_db()
    try:
        if market:
            rows = conn.execute(
                "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=? ORDER BY market", (pick_date, market)
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT * FROM radar_daily_picks WHERE pick_date=? ORDER BY market", (pick_date,)
            ).fetchall()
        deleted_items = _radar_picks_rows_payload(rows)
        if rows and not dry_run:
            if market:
                conn.execute("DELETE FROM radar_daily_picks WHERE pick_date=? AND market=?", (pick_date, market))
            else:
                conn.execute("DELETE FROM radar_daily_picks WHERE pick_date=?", (pick_date,))
            conn.commit()
        remaining = conn.execute(
            "SELECT COUNT(*) FROM radar_daily_picks WHERE pick_date=?", (pick_date,)
        ).fetchone()[0]
    finally:
        conn.close()
    return jsonify(
        ok=True, date=pick_date, market=(market or "all"), dryRun=dry_run,
        deleted=(not dry_run), deletedCount=(0 if dry_run else len(deleted_items)),
        candidates=deleted_items, remaining=remaining,
    )


# 회의용 읽기 전용 미리보기 전용 GET (프리뷰 토큰만 허용 · X-Master-Pin 불필요/불허)
@app.get("/api/preview/radar/coin")
def preview_radar_coin():
    denied = _preview_guard()
    if denied:
        return denied
    return _radar_respond("coin", include_stable=True, attach_locked=True)


@app.get("/api/preview/radar/kr")
def preview_radar_kr():
    denied = _preview_guard()
    if denied:
        return denied
    return _radar_respond("kr", include_stable=True, attach_locked=True)


# ===========================================================================
# MASTER-ONLY SCORECARD (📊 성적표: 월간 수익률 달력 + 날짜별 상세)
# - 마스터 전용(_radar_guard 401). 직원·고객 비노출.
# - 전용 테이블 radar_scorecard 만 lazy 생성 (기존 DB 테이블·데이터 무접촉)
# - 비어 있으면 2026년 12월 예시 데이터(is_demo=1)를 시드.
# - 추후 실제 기록(is_demo=0)이 1건이라도 쌓이면 리얼 데이터만 자동으로 보여줌.
# ===========================================================================
SCORECARD_TARGET_PCT = {k: v["targetPct"] for k, v in RADAR_PLAN.items()}
SCORECARD_LOWER_PCT = {k: v["lowerPct"] for k, v in RADAR_PLAN.items()}
SCORECARD_RR_RATIO = {k: v["rrRatio"] for k, v in RADAR_PLAN.items()}
# 데모 시드 버전 — 버전이 바뀌면 is_demo=1(시뮬레이션) 행만 교체하고 is_demo=0(실제 기록)은 절대 건드리지 않음
SCORECARD_SEED_VERSION = "2026-12-aggressive-v3-top3"
SCORECARD_DEMO_BADGE = "12월 시뮬레이션"
SCORECARD_NOTICE = "※ 포착가 대비 장중 최고 도달 기준 · 손절 참고선 -5% · 매일 아침 포착 종목을 자동 고정해 사후 수정 없이 투명하게 기록됩니다."
SCORECARD_TABLE_SQL = """
CREATE TABLE IF NOT EXISTS radar_scorecard (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    market TEXT NOT NULL DEFAULT 'coin',
    trade_date TEXT NOT NULL,
    week_label TEXT NOT NULL DEFAULT '',
    symbol_name TEXT NOT NULL,
    symbol_code TEXT NOT NULL DEFAULT '',
    base_price REAL NOT NULL DEFAULT 0,
    peak_price REAL NOT NULL DEFAULT 0,
    close_price REAL NOT NULL DEFAULT 0,
    peak_pct REAL NOT NULL DEFAULT 0,
    close_pct REAL NOT NULL DEFAULT 0,
    result TEXT NOT NULL DEFAULT '',
    is_demo INTEGER NOT NULL DEFAULT 1,
    created_at_kst TEXT NOT NULL
)
"""
# (market, YYYY-MM-DD, 종목명, 코드, 아침 기준가, 장중 최고가, 마감/현재가)
# 거래대금 폭발 탄력 종목 기준 · 12월 시뮬레이션 (상단 목표 코인 +10% / 국내주식 +7%, 손절 참고선 -5% 공통, 수익비 코인 2:1 · 국내주식 1.4:1)
# 오늘 신호 TOP 3와 일관: 기록 있는 모든 날짜에 하루 3종목씩.
#   - 코인: 2026-12-01 ~ 12-21 매일 3종목 = 21일 × 3 = 63건 (승률 65.1%, 평균 최고 +10.0%, 평균 마감 +3.7%)
#   - 국내주식: 2026-12-01 ~ 12-21 평일 거래일 15일 × 3 = 45건 (승률 66.7%, 평균 최고 +7.3%, 평균 마감 +3.3%)
# 미도달(손실) 건도 숨기지 않고 그대로 포함.
SCORECARD_DEMO_SEED = [
    ("coin", "2026-12-01", "비트코인", "BTC", 126500000, 144463000, 138644000),
    ("coin", "2026-12-01", "이더리움", "ETH", 4120000, 4288920, 4021120),
    ("coin", "2026-12-01", "솔라나", "SOL", 265000, 296270, 283285),
    ("coin", "2026-12-02", "리플", "XRP", 3120, 3507, 3363),
    ("coin", "2026-12-02", "도지코인", "DOGE", 312, 323, 303),
    ("coin", "2026-12-02", "수이", "SUI", 4850, 5505, 5248),
    ("coin", "2026-12-03", "에이다", "ADA", 1020, 1130, 1075),
    ("coin", "2026-12-03", "아발란체", "AVAX", 52000, 58708, 55692),
    ("coin", "2026-12-03", "체인링크", "LINK", 26800, 29855, 28488),
    ("coin", "2026-12-04", "트론", "TRX", 405, 417, 398),
    ("coin", "2026-12-04", "스텔라루멘", "XLM", 498, 558, 535),
    ("coin", "2026-12-04", "헤데라", "HBAR", 288, 302, 279),
    ("coin", "2026-12-05", "비트코인", "BTC", 127800000, 147736800, 141602400),
    ("coin", "2026-12-05", "이더리움", "ETH", 4180000, 4648160, 4434980),
    ("coin", "2026-12-05", "솔라나", "SOL", 268000, 281936, 258620),
    ("coin", "2026-12-06", "리플", "XRP", 3150, 3248, 3084),
    ("coin", "2026-12-06", "수이", "SUI", 4920, 5456, 5235),
    ("coin", "2026-12-06", "헤데라", "HBAR", 290, 321, 308),
    ("coin", "2026-12-07", "에이다", "ADA", 1035, 1099, 993),
    ("coin", "2026-12-07", "아발란체", "AVAX", 52800, 60086, 57341),
    ("coin", "2026-12-07", "도지코인", "DOGE", 320, 367, 349),
    ("coin", "2026-12-08", "트론", "TRX", 412, 456, 432),
    ("coin", "2026-12-08", "스텔라루멘", "XLM", 505, 535, 486),
    ("coin", "2026-12-08", "체인링크", "LINK", 27100, 30515, 29241),
    ("coin", "2026-12-09", "비트코인", "BTC", 129200000, 139277600, 123256800),
    ("coin", "2026-12-09", "이더리움", "ETH", 4260000, 4958640, 4737120),
    ("coin", "2026-12-09", "솔라나", "SOL", 272000, 305184, 292128),
    ("coin", "2026-12-10", "리플", "XRP", 3210, 3582, 3422),
    ("coin", "2026-12-10", "도지코인", "DOGE", 325, 339, 316),
    ("coin", "2026-12-10", "수이", "SUI", 5010, 5536, 5220),
    ("coin", "2026-12-11", "에이다", "ADA", 1060, 1199, 1148),
    ("coin", "2026-12-11", "아발란체", "AVAX", 54200, 60921, 57994),
    ("coin", "2026-12-11", "체인링크", "LINK", 27600, 30608, 29035),
    ("coin", "2026-12-12", "트론", "TRX", 418, 432, 409),
    ("coin", "2026-12-12", "스텔라루멘", "XLM", 512, 538, 494),
    ("coin", "2026-12-12", "이더리움", "ETH", 4340000, 4852120, 4635120),
    ("coin", "2026-12-13", "비트코인", "BTC", 130400000, 147612800, 140962400),
    ("coin", "2026-12-13", "이더리움", "ETH", 4340000, 4626440, 4157720),
    ("coin", "2026-12-13", "솔라나", "SOL", 278000, 309970, 296070),
    ("coin", "2026-12-14", "리플", "XRP", 3280, 3556, 3123),
    ("coin", "2026-12-14", "도지코인", "DOGE", 332, 379, 362),
    ("coin", "2026-12-14", "수이", "SUI", 5080, 5730, 5471),
    ("coin", "2026-12-15", "에이다", "ADA", 1085, 1250, 1195),
    ("coin", "2026-12-15", "아발란체", "AVAX", 55100, 57800, 53227),
    ("coin", "2026-12-15", "체인링크", "LINK", 28000, 31108, 29652),
    ("coin", "2026-12-16", "트론", "TRX", 423, 446, 407),
    ("coin", "2026-12-16", "스텔라루멘", "XLM", 518, 532, 509),
    ("coin", "2026-12-16", "헤데라", "HBAR", 300, 332, 315),
    ("coin", "2026-12-17", "비트코인", "BTC", 131800000, 156314800, 148143200),
    ("coin", "2026-12-17", "이더리움", "ETH", 4420000, 5034380, 4808960),
    ("coin", "2026-12-17", "솔라나", "SOL", 282000, 316686, 303432),
    ("coin", "2026-12-18", "리플", "XRP", 3360, 3760, 3592),
    ("coin", "2026-12-18", "도지코인", "DOGE", 338, 361, 323),
    ("coin", "2026-12-18", "수이", "SUI", 5160, 5903, 5645),
    ("coin", "2026-12-19", "에이다", "ADA", 1105, 1147, 1077),
    ("coin", "2026-12-19", "아발란체", "AVAX", 56000, 63448, 60480),
    ("coin", "2026-12-19", "체인링크", "LINK", 28300, 31356, 29885),
    ("coin", "2026-12-20", "트론", "TRX", 428, 448, 415),
    ("coin", "2026-12-20", "스텔라루멘", "XLM", 522, 554, 501),
    ("coin", "2026-12-20", "헤데라", "HBAR", 303, 338, 322),
    ("coin", "2026-12-21", "비트코인", "BTC", 132600000, 152224800, 144931800),
    ("coin", "2026-12-21", "이더리움", "ETH", 4480000, 4802560, 4269440),
    ("coin", "2026-12-21", "솔라나", "SOL", 286000, 316316, 299156),
    ("kr", "2026-12-01", "삼성전자", "005930", 178000, 193308, 188858),
    ("kr", "2026-12-01", "SK하이닉스", "000660", 1195000, 1307330, 1281040),
    ("kr", "2026-12-01", "현대차", "005380", 312000, 321984, 305448),
    ("kr", "2026-12-02", "한화에어로스페이스", "012450", 1050000, 1131900, 1101450),
    ("kr", "2026-12-02", "두산에너빌리티", "034020", 88500, 92571, 85845),
    ("kr", "2026-12-02", "기아", "000270", 128000, 137472, 134656),
    ("kr", "2026-12-03", "알테오젠", "196170", 425000, 472600, 460700),
    ("kr", "2026-12-03", "에코프로", "086520", 92000, 101016, 98164),
    ("kr", "2026-12-03", "HLB", "028300", 68000, 75140, 72828),
    ("kr", "2026-12-04", "NAVER", "035420", 248000, 255192, 243536),
    ("kr", "2026-12-04", "카카오", "035720", 58300, 61273, 56434),
    ("kr", "2026-12-04", "삼성바이오로직스", "207940", 1450000, 1560200, 1528300),
    ("kr", "2026-12-07", "셀트리온", "068270", 235000, 253565, 245810),
    ("kr", "2026-12-07", "LG에너지솔루션", "373220", 445000, 461465, 433875),
    ("kr", "2026-12-07", "KB금융", "105560", 138000, 149454, 146280),
    ("kr", "2026-12-08", "현대로템", "064350", 195000, 219180, 212160),
    ("kr", "2026-12-08", "삼성전자", "005930", 181000, 188602, 177561),
    ("kr", "2026-12-08", "두산에너빌리티", "034020", 91200, 98587, 96034),
    ("kr", "2026-12-09", "SK하이닉스", "000660", 1232000, 1357664, 1325632),
    ("kr", "2026-12-09", "에코프로", "086520", 94000, 102366, 99452),
    ("kr", "2026-12-09", "HLB", "028300", 69500, 75824, 73809),
    ("kr", "2026-12-10", "현대차", "005380", 316000, 340332, 331800),
    ("kr", "2026-12-10", "카카오", "035720", 60100, 65208, 63946),
    ("kr", "2026-12-10", "알테오젠", "196170", 440000, 463760, 425480),
    ("kr", "2026-12-11", "NAVER", "035420", 251000, 273088, 268319),
    ("kr", "2026-12-11", "한화에어로스페이스", "012450", 1085000, 1192415, 1164205),
    ("kr", "2026-12-11", "기아", "000270", 130500, 134546, 127629),
    ("kr", "2026-12-14", "삼성바이오로직스", "207940", 1470000, 1521450, 1430310),
    ("kr", "2026-12-14", "셀트리온", "068270", 238000, 255850, 249186),
    ("kr", "2026-12-14", "LG에너지솔루션", "373220", 452000, 473696, 436632),
    ("kr", "2026-12-15", "두산에너빌리티", "034020", 93000, 101928, 99045),
    ("kr", "2026-12-15", "KB금융", "105560", 140500, 151459, 147666),
    ("kr", "2026-12-15", "현대로템", "064350", 202000, 225836, 218564),
    ("kr", "2026-12-16", "삼성전자", "005930", 183500, 198547, 193776),
    ("kr", "2026-12-16", "알테오젠", "196170", 448000, 493248, 481152),
    ("kr", "2026-12-16", "NAVER", "035420", 254000, 260604, 249936),
    ("kr", "2026-12-17", "SK하이닉스", "000660", 1258000, 1373736, 1343544),
    ("kr", "2026-12-17", "현대차", "005380", 320000, 345600, 337600),
    ("kr", "2026-12-17", "에코프로", "086520", 96000, 100224, 93216),
    ("kr", "2026-12-18", "카카오", "035720", 61200, 65668, 63770),
    ("kr", "2026-12-18", "HLB", "028300", 71000, 75118, 68799),
    ("kr", "2026-12-18", "한화에어로스페이스", "012450", 1110000, 1215450, 1186590),
    ("kr", "2026-12-21", "기아", "000270", 132000, 136488, 128832),
    ("kr", "2026-12-21", "삼성바이오로직스", "207940", 1485000, 1609740, 1578555),
    ("kr", "2026-12-21", "셀트리온", "068270", 241000, 250640, 233047),
]


SCORECARD_META_TABLE_SQL = """
CREATE TABLE IF NOT EXISTS radar_scorecard_meta (
    k TEXT PRIMARY KEY,
    v TEXT NOT NULL
)
"""


def _scorecard_conn():
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute(SCORECARD_TABLE_SQL)
    conn.execute(SCORECARD_META_TABLE_SQL)
    # 실제 기록(is_demo=0) 중복 방지 — (시장, 거래일, 종목코드) 유일 (예시 시드 행은 제외)
    try:
        conn.execute(
            "CREATE UNIQUE INDEX IF NOT EXISTS idx_radar_scorecard_real_uniq "
            "ON radar_scorecard (market, trade_date, symbol_code) WHERE is_demo=0"
        )
        conn.commit()
    except Exception:
        pass
    return conn


def _scorecard_result(market, peak_pct, close_pct):
    target = SCORECARD_TARGET_PCT.get(market, 3.0)
    if peak_pct >= target:
        return "목표도달"
    if abs(close_pct) <= 1.0:
        return "보합"
    return "미도달"


def _scorecard_week_label(trade_date):
    try:
        d = datetime.strptime(trade_date, "%Y-%m-%d")
    except Exception:
        return ""
    return f"{d.month}월 {((d.day - 1) // 7) + 1}주차"


def _scorecard_seed_if_empty(conn):
    # 데모 시드 버전 관리: 버전이 바뀌면 시뮬레이션(is_demo=1) 행만 깔끔하게 교체하고
    # 실제 기록(is_demo=0)은 한 건도 건드리지 않는다.
    # 2026-12-28: 실제 기록(is_demo=0)이 들어온 시장은 예시(시뮬레이션) 행을 즉시 제거하고 다시 시드하지 않는다
    #   → 12/01~12/21 가짜 예시 데이터가 실제 기록과 섞여 보이지 않게 정리.
    conn.execute(SCORECARD_META_TABLE_SQL)
    real_markets = {r["market"] for r in conn.execute("SELECT DISTINCT market FROM radar_scorecard WHERE is_demo=0").fetchall()}
    if real_markets:
        ph = ",".join("?" for _ in real_markets)
        cur = conn.execute(f"DELETE FROM radar_scorecard WHERE is_demo=1 AND market IN ({ph})", tuple(sorted(real_markets)))
        if cur.rowcount:
            conn.commit()
    meta_row = conn.execute("SELECT v FROM radar_scorecard_meta WHERE k='demo_seed_version'").fetchone()
    cur_ver = meta_row["v"] if meta_row else ""
    demo_n = conn.execute("SELECT COUNT(*) AS c FROM radar_scorecard WHERE is_demo=1").fetchone()["c"]
    if cur_ver == SCORECARD_SEED_VERSION and demo_n > 0:
        return
    if cur_ver != SCORECARD_SEED_VERSION and demo_n > 0:
        conn.execute("DELETE FROM radar_scorecard WHERE is_demo=1")
        demo_n = 0
        conn.commit()
    if demo_n > 0:
        return
    seed_markets = [m for m in ("coin", "kr") if m not in real_markets]
    if not seed_markets:
        conn.execute("INSERT OR REPLACE INTO radar_scorecard_meta (k, v) VALUES ('demo_seed_version', ?)", (SCORECARD_SEED_VERSION,))
        conn.commit()
        return
    now_s = _radar_kst_str()
    for market, dstr, name, code, base, peak, close in SCORECARD_DEMO_SEED:
        if market not in seed_markets:
            continue
        peak_pct = round((peak - base) / base * 100.0, 2)
        close_pct = round((close - base) / base * 100.0, 2)
        result = _scorecard_result(market, peak_pct, close_pct)
        conn.execute(
            "INSERT INTO radar_scorecard (market, trade_date, week_label, symbol_name, symbol_code, base_price, peak_price, close_price, peak_pct, close_pct, result, is_demo, created_at_kst) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (market, dstr, _scorecard_week_label(dstr), name, code, base, peak, close, peak_pct, close_pct, result, 1, now_s),
        )
    conn.execute("INSERT OR REPLACE INTO radar_scorecard_meta (k, v) VALUES ('demo_seed_version', ?)", (SCORECARD_SEED_VERSION,))
    conn.commit()


# ===========================================================================
# 성적표 실제 기록 자동 적재 (2026-12-28)
# - radar_daily_picks(실제 고정 픽: 09:05/09:09) → radar_scorecard(is_demo=0) 자동 UPSERT.
# - 휴장일·주말(빨간날·토·일)은 주식·코인 모두 기록하지 않는다(send_alert.py 와 동일 규칙).
# - 장중 최고가 = 고정 시점 이후 실제 분봉 고가 · 마감가 = 정규장 종가 — 지어낸 값 없음.
#   · 코인  : 업비트 일봉(09:00 KST~다음 날 09:00 KST) 고가·종가 + 고정 직전 1분봉(고정 전 고가 확인)
#   · 국내주식: Yahoo 1분봉(고정 전/후 고가) + 일봉 종가(정규장 15:30 종가 = 15:35 알림과 동일 기준)
# - 장중에는 최신 시세(현재가)로 계속 갱신되고, 장마감 후 확정값으로 다시 덮어쓴다.
# ===========================================================================
KRX_HOLIDAYS = {
    # 2026
    "2026-01-01", "2026-02-16", "2026-02-17", "2026-02-18",
    "2026-03-02", "2026-05-01", "2026-05-05", "2026-05-25",
    "2026-06-03", "2026-08-17", "2026-09-24", "2026-09-25",
    "2026-10-05", "2026-10-09", "2026-12-25", "2026-12-31",
    # 2027
    "2027-01-01", "2027-02-05", "2027-02-06", "2027-02-08", "2027-02-09",
    "2027-03-01", "2027-05-01", "2027-05-05", "2027-05-13",
    "2027-08-16", "2027-09-14", "2027-09-15", "2027-09-16",
    "2027-10-04", "2027-10-11", "2027-12-27", "2027-12-31",
}
SCORECARD_AUTO_SYNC_MIN_GAP_SEC = 55


def _scorecard_is_trading_day(trade_date):
    """빨간날(KRX 공휴일·대체공휴일·연말 폐장일)과 주말(토·일)은 주식·코인 모두 기록하지 않는다."""
    try:
        d = datetime.strptime(str(trade_date or ""), "%Y-%m-%d")
    except Exception:
        return False
    return d.weekday() < 5 and str(trade_date) not in KRX_HOLIDAYS


def _scorecard_pick_datetime(trade_date, picked_at_kst):
    """'2026-12-28 09:09:35 KST' → KST datetime."""
    try:
        s = str(picked_at_kst or "").strip().replace(" KST", "")
        if s.startswith(str(trade_date)):
            return datetime.strptime(s[:19], "%Y-%m-%d %H:%M:%S").replace(tzinfo=KST)
    except Exception:
        pass
    try:
        return datetime.strptime(str(trade_date) + " 09:05:00", "%Y-%m-%d %H:%M:%S").replace(tzinfo=KST)
    except Exception:
        return None


def _scorecard_finalized_now(market, trade_date, now=None):
    """그 날 기록이 마감 확정됐는지 — 국내주식은 15:35(정규장 종가 확정) 이후, 코인은 다음 날 09:02(업비트 일봉 마감 09:00) 이후."""
    now = now or datetime.now(KST)
    try:
        d0 = datetime.strptime(str(trade_date), "%Y-%m-%d").replace(tzinfo=KST)
        if market == "kr":
            return now >= d0.replace(hour=15, minute=35)
        return now >= (d0 + timedelta(days=1)).replace(hour=9, minute=2)
    except Exception:
        return False


def _scorecard_upbit_post_max(code, pick_dt, end_dt, headers):
    """업비트 1분봉에서 고정 시각(분) 이후 ~ end_dt 구간의 최고가 (고정 전에 당일 고가가 찍힌 경우 보정용)."""
    hi = None
    pick_min = pick_dt.replace(second=0, microsecond=0)
    cursor = end_dt + timedelta(minutes=1)
    for _ in range(12):
        try:
            r = requests.get(
                "https://api.upbit.com/v1/candles/minutes/1",
                params={"market": code, "to": cursor.strftime("%Y-%m-%dT%H:%M:%S+09:00"), "count": 200},
                headers=headers, timeout=(2.5, 6.0),
            )
            r.raise_for_status()
            batch = r.json() or []
        except Exception:
            break
        if not batch:
            break
        oldest = None
        for c in batch:
            t = str(c.get("candle_date_time_kst") or "")[:16]
            try:
                dt = datetime.strptime(t, "%Y-%m-%dT%H:%M").replace(tzinfo=KST)
            except Exception:
                continue
            if oldest is None or dt < oldest:
                oldest = dt
            # end_dt(다음 날 09:00 등) 시각의 봉은 다음 구간에 속하므로 제외(open interval)
            if dt <= pick_min or dt >= end_dt:
                continue
            h = _radar_num(c.get("high_price"))
            if h and (hi is None or h > hi):
                hi = h
        if oldest is None or oldest <= pick_min:
            break
        cursor = oldest - timedelta(minutes=1)
    return hi


def _scorecard_upbit_day_stats(code, trade_date, pick_dt, now=None):
    """코인: 업비트 일봉(09:00 KST~다음 날 09:00 KST) 기준 (고정 시점 이후 최고가, 종가/현재가). 실패 시 None."""
    now = now or datetime.now(KST)
    if not re.match(r"^KRW-[0-9A-Za-z]+$", str(code or "")):
        return None
    headers = {"User-Agent": "Mozilla/5.0 (GSI-ProDesk master radar)", "Accept": "application/json"}
    day_start = datetime.strptime(trade_date, "%Y-%m-%d").replace(hour=9, minute=0, tzinfo=KST)
    day_end = day_start + timedelta(days=1)
    if day_start > now:
        return None
    want = day_start.strftime("%Y-%m-%dT%H:%M")
    day = None
    try:
        to_dt = min(day_end, now) + timedelta(minutes=1)
        r = requests.get(
            "https://api.upbit.com/v1/candles/days",
            params={"market": code, "to": to_dt.strftime("%Y-%m-%dT%H:%M:%S+09:00"), "count": 2},
            headers=headers, timeout=(2.5, 6.0),
        )
        r.raise_for_status()
        for c in (r.json() or []):
            if str(c.get("candle_date_time_kst") or "").startswith(want):
                day = c
                break
    except Exception as e:
        app.logger.warning("scorecard upbit day %s failed: %s", code, str(e)[:160])
        return None
    if not day:
        return None
    day_high = _radar_num(day.get("high_price"))
    close = _radar_num(day.get("trade_price"))
    if not day_high or not close:
        return None
    # 고정 이전(09:00 ~ pick 분) 1분봉으로 '당일 고가가 고정 전에 찍혔는지' 확인
    pre_max = None
    pick_min = pick_dt.replace(second=0, microsecond=0)
    try:
        pre_count = int((pick_min - day_start).total_seconds() // 60) + 2
        pre_count = max(2, min(200, pre_count))
        r = requests.get(
            "https://api.upbit.com/v1/candles/minutes/1",
            params={"market": code, "to": (pick_min + timedelta(minutes=1)).strftime("%Y-%m-%dT%H:%M:%S+09:00"), "count": pre_count},
            headers=headers, timeout=(2.5, 6.0),
        )
        r.raise_for_status()
        for c in (r.json() or []):
            t = str(c.get("candle_date_time_kst") or "")[:16]
            try:
                dt = datetime.strptime(t, "%Y-%m-%dT%H:%M").replace(tzinfo=KST)
            except Exception:
                continue
            if day_start <= dt <= pick_min:
                h = _radar_num(c.get("high_price"))
                if h and (pre_max is None or h > pre_max):
                    pre_max = h
    except Exception as e:
        app.logger.warning("scorecard upbit pre %s failed: %s", code, str(e)[:160])
    if pre_max is None or day_high > pre_max + 1e-12:
        return day_high, close
    # 당일 고가가 이미 고정 전에 찍힘 → 고정 시각 이후 1분봉에서 최고가만 따로 확인
    post_max = _scorecard_upbit_post_max(code, pick_dt, min(now, day_end), headers)
    return (post_max if post_max else None), close


def _scorecard_kr_day_stats(code, trade_date, pick_dt, now=None):
    """국내주식: Yahoo 1분봉(고정 전/후 고가) + 일봉 종가(정규장 15:30 종가) → (고정 이후 최고가, 종가). 실패 시 None."""
    now = now or datetime.now(KST)
    if not re.match(r"^[0-9A-Za-z]{6}$", str(code or "")):
        return None
    d0 = datetime.strptime(trade_date, "%Y-%m-%d").replace(tzinfo=KST)
    if d0 > now:
        return None
    yhdr = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
    intraday = None
    yahoo_sym = None
    p1 = d0.replace(hour=8, minute=50)
    p2 = d0.replace(hour=16, minute=0)
    for suf in (".KQ", ".KS"):
        sym = str(code) + suf
        try:
            r = requests.get(
                f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}",
                params={"period1": int(p1.timestamp()), "period2": int(p2.timestamp()), "interval": "1m", "includePrePost": "false"},
                headers=yhdr, timeout=(2.5, 7.0),
            )
            r.raise_for_status()
            res = ((r.json() or {}).get("chart") or {}).get("result") or []
            if res and res[0].get("timestamp"):
                intraday = res[0]
                yahoo_sym = sym
                break
        except Exception:
            continue
    if intraday is None:
        return None
    pick_min = pick_dt.replace(second=0, microsecond=0)
    pre_max = None
    post_max = None
    last_close = None
    try:
        q = (intraday.get("indicators") or {}).get("quote", [{}])[0]
        for i, t in enumerate(intraday.get("timestamp") or []):
            dt = datetime.fromtimestamp(t, KST)
            if dt.strftime("%Y-%m-%d") != trade_date:
                continue
            h = _radar_num((q.get("high") or [None] * (i + 1))[i])
            c = _radar_num((q.get("close") or [None] * (i + 1))[i])
            if c:
                last_close = c
            if not h:
                continue
            if dt <= pick_min:
                if pre_max is None or h > pre_max:
                    pre_max = h
            else:
                if post_max is None or h > post_max:
                    post_max = h
    except Exception:
        pass
    day_high = None
    day_close = None
    try:
        r = requests.get(
            f"https://query1.finance.yahoo.com/v8/finance/chart/{yahoo_sym}",
            params={
                "period1": int((d0 - timedelta(days=1)).timestamp()),
                "period2": int((d0 + timedelta(days=1, hours=12)).timestamp()),
                "interval": "1d", "includePrePost": "false",
            },
            headers=yhdr, timeout=(2.5, 7.0),
        )
        r.raise_for_status()
        dres = ((r.json() or {}).get("chart") or {}).get("result") or []
        if dres:
            dq = (dres[0].get("indicators") or {}).get("quote", [{}])[0]
            for i, t in enumerate(dres[0].get("timestamp") or []):
                dt = datetime.fromtimestamp(t, KST)
                if dt.strftime("%Y-%m-%d") == trade_date:
                    day_high = _radar_num((dq.get("high") or [None] * (i + 1))[i])
                    day_close = _radar_num((dq.get("close") or [None] * (i + 1))[i])
                    break
    except Exception as e:
        app.logger.warning("scorecard kr daily %s failed: %s", yahoo_sym, str(e)[:160])
    close = day_close if day_close else last_close
    if not close:
        return None
    peak_high = post_max or 0.0
    # 일봉 고가가 고정 전 고가보다 높으면(= 고정 이후에 찍힌 고가) 그 값을 반영한다.
    if day_high and (pre_max is None or day_high > pre_max + 1e-9):
        peak_high = max(peak_high, day_high)
    if close > peak_high:
        peak_high = close
    return (peak_high or None), close


def _scorecard_upsert_real(conn, market, trade_date, name, code, base, peak, close):
    """radar_scorecard(is_demo=0) 실제 기록 1행 UPSERT — (market, trade_date, symbol_code) 유일."""
    try:
        base = float(base); peak = float(peak); close = float(close)
    except Exception:
        return False
    if base <= 0 or peak <= 0 or close <= 0:
        return False
    if peak < base:
        peak = base
    peak_pct = round((peak - base) / base * 100.0, 2)
    close_pct = round((close - base) / base * 100.0, 2)
    result = _scorecard_result(market, peak_pct, close_pct)
    now_s = _radar_kst_str()
    code_s = str(code or "")
    existing = conn.execute(
        "SELECT id FROM radar_scorecard WHERE market=? AND trade_date=? AND symbol_code=? AND is_demo=0",
        (market, trade_date, code_s),
    ).fetchone()
    if not existing:
        try:
            conn.execute(
                "INSERT INTO radar_scorecard (market, trade_date, week_label, symbol_name, symbol_code, base_price, peak_price, close_price, peak_pct, close_pct, result, is_demo, created_at_kst) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,0,?)",
                (market, trade_date, _scorecard_week_label(trade_date), name, code_s, round(base, 6), round(peak, 6),
                 round(close, 6), peak_pct, close_pct, result, now_s),
            )
            return True
        except sqlite3.IntegrityError:
            # 동시 요청(백그라운드 자동 적재 등)이 먼저 넣은 경우 → 같은 행 UPDATE로 전환
            existing = conn.execute(
                "SELECT id FROM radar_scorecard WHERE market=? AND trade_date=? AND symbol_code=? AND is_demo=0",
                (market, trade_date, code_s),
            ).fetchone()
            if not existing:
                raise
    conn.execute(
        "UPDATE radar_scorecard SET week_label=?, symbol_name=?, base_price=?, peak_price=?, close_price=?, "
        "peak_pct=?, close_pct=?, result=? WHERE id=?",
        (_scorecard_week_label(trade_date), name, round(base, 6), round(peak, 6), round(close, 6),
         peak_pct, close_pct, result, existing["id"]),
    )
    return True


def _scorecard_sync_pick_row(conn, row, now=None, dry_run=False):
    """radar_daily_picks 1행 → radar_scorecard(is_demo=0) 자동 반영."""
    now = now or datetime.now(KST)
    market = str(row["market"] or "")
    trade_date = str(row["pick_date"] or "")
    picked_at = str(row["picked_at_kst"] or "")
    out = {"market": market, "date": trade_date, "pickedAtKst": picked_at, "rows": [], "skipped": False, "reason": ""}
    if market not in ("kr", "coin"):
        out["skipped"] = True; out["reason"] = "bad_market"; return out
    if not _scorecard_is_trading_day(trade_date):
        out["skipped"] = True; out["reason"] = "holiday_or_weekend"; return out
    pick_dt = _scorecard_pick_datetime(trade_date, picked_at)
    if pick_dt is None:
        out["skipped"] = True; out["reason"] = "bad_picked_at"; return out
    if pick_dt > now:
        out["skipped"] = True; out["reason"] = "future"; return out
    try:
        raw_items = json.loads(row["items_json"] or "[]")
    except Exception:
        raw_items = []
    for it in raw_items[:3]:
        if not isinstance(it, dict):
            continue
        code = str(it.get("code") or "")
        name = str(it.get("name") or code)
        base = _radar_num(it.get("refPrice"))
        if not base or base <= 0:
            continue
        if market == "coin":
            stats = _scorecard_upbit_day_stats(code, trade_date, pick_dt, now)
        else:
            stats = _scorecard_kr_day_stats(code, trade_date, pick_dt, now)
        if not stats:
            out["rows"].append({"code": code, "name": name, "ok": False, "error": "no_market_data"})
            continue
        peak_high, close = stats
        peak = max(base, peak_high or base)
        peak_pct = round((peak - base) / base * 100.0, 2)
        close_pct = round((close - base) / base * 100.0, 2)
        if dry_run:
            ok = True
        else:
            ok = _scorecard_upsert_real(conn, market, trade_date, name, code, base, peak, close)
        out["rows"].append({
            "code": code, "name": name, "ok": bool(ok),
            "base": base, "peak": round(peak, 6), "close": round(close, 6),
            "peakPct": peak_pct, "closePct": close_pct,
            "result": _scorecard_result(market, peak_pct, close_pct),
        })
    if not dry_run:
        conn.commit()
        # 마감이 확정된 날짜는 표시해 두어 자동 최근 스윕에서 불필요한 재계산을 건너뛴다(명시적 dates 요청은 강제 재계산).
        if out["rows"] and _scorecard_finalized_now(market, trade_date, now):
            try:
                conn.execute(
                    "INSERT OR REPLACE INTO radar_scorecard_meta (k, v) VALUES (?, ?)",
                    (f"final_{market}_{trade_date}", now.strftime("%Y-%m-%d %H:%M:%S")),
                )
                conn.commit()
            except Exception:
                pass
    return out


def _scorecard_sync_from_picks(market=None, dates=None, days=8, now=None, dry_run=False, force=None):
    """radar_daily_picks → radar_scorecard(is_demo=0) 일괄 동기화.
    - dates 지정 시 그 날짜만(명시 요청 → force 재계산), 아니면 최근 `days`일 내 고정 픽 전체(이미 마감 확정된 날짜는 스킵).
    - 휴장일·주말은 자동 스킵(기록 안 함)."""
    now = now or datetime.now(KST)
    today = now.strftime("%Y-%m-%d")
    if force is None:
        force = bool(dates)
    conn = _scorecard_conn()
    results = []
    date_list = []
    try:
        if dates:
            date_list = sorted({d for d in dates if _radar_valid_date(d) and d <= today})
        else:
            start = (now - timedelta(days=max(1, int(days or 8)))).strftime("%Y-%m-%d")
            q = "SELECT DISTINCT pick_date FROM radar_daily_picks WHERE pick_date >= ? AND pick_date <= ?"
            params = [start, today]
            if market:
                q += " AND market=?"
                params.append(market)
            date_list = [r["pick_date"] for r in conn.execute(q + " ORDER BY pick_date", params).fetchall()]
        for d in date_list:
            if market:
                rows = conn.execute(
                    "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=? ORDER BY market", (d, market)
                ).fetchall()
            else:
                rows = conn.execute("SELECT * FROM radar_daily_picks WHERE pick_date=? ORDER BY market", (d,)).fetchall()
            for row in rows:
                rm = str(row["market"] or "")
                if not force and not dry_run:
                    fin = conn.execute(
                        "SELECT 1 FROM radar_scorecard_meta WHERE k=?", (f"final_{rm}_{d}",)
                    ).fetchone()
                    if fin:
                        results.append({"market": rm, "date": d, "skipped": True, "reason": "already_final", "rows": []})
                        continue
                try:
                    results.append(_scorecard_sync_pick_row(conn, row, now=now, dry_run=dry_run))
                except Exception as e:
                    app.logger.warning("scorecard sync %s %s failed: %s", d, rm, str(e)[:160])
                    results.append({"market": rm, "date": d, "skipped": True, "reason": "error", "rows": []})
    finally:
        conn.close()
    return {"ok": True, "generatedAtKst": _radar_kst_str(now), "dates": date_list, "results": results}


def _scorecard_auto_sync_today(kind, pick_date, now=None):
    """오늘 고정 픽 실시간 조회(picks/today) 시 성적표 오늘 행을 실제 분봉 기준으로 갱신 (55초 스로틀, 마감 확정 시 1회 강제)."""
    if os.environ.get("GSI_SCORECARD_AUTO_SYNC", "1") == "0":
        return None
    now = now or datetime.now(KST)
    try:
        conn = _scorecard_conn()
        try:
            if conn.execute("SELECT 1 FROM radar_scorecard_meta WHERE k=?", (f"final_{kind}_{pick_date}",)).fetchone():
                return None
            is_final_now = _scorecard_finalized_now(kind, pick_date, now)
            key = f"auto_sync_{kind}_{pick_date}"
            row = conn.execute("SELECT v FROM radar_scorecard_meta WHERE k=?", (key,)).fetchone()
            last = _radar_num(row["v"]) if row else None
            if (not is_final_now) and last is not None and (time.time() - last) < SCORECARD_AUTO_SYNC_MIN_GAP_SEC:
                return None
            conn.execute("INSERT OR REPLACE INTO radar_scorecard_meta (k, v) VALUES (?, ?)", (key, str(time.time())))
            conn.commit()
            prow = conn.execute(
                "SELECT * FROM radar_daily_picks WHERE pick_date=? AND market=?", (pick_date, kind)
            ).fetchone()
            if not prow:
                return None
            return _scorecard_sync_pick_row(conn, prow, now=now)
        finally:
            conn.close()
    except Exception as e:
        app.logger.warning("scorecard auto sync today %s %s failed: %s", kind, pick_date, str(e)[:160])
        return None


def _scorecard_auto_sync_after_lock(kind, pick_date, now=None):
    """고정 픽 저장 직후(09:05): 오늘 행 생성 + 최근 7일 미확정 마감(전날 코인 09:00 마감 등) 재계산.
    알림 발송을 늦추지 않도록 백그라운드 스레드에서 실행한다."""
    if os.environ.get("GSI_SCORECARD_AUTO_SYNC", "1") == "0":
        return None
    try:
        t = threading.Thread(
            target=_scorecard_sync_from_picks,
            kwargs={"market": kind, "days": 7, "now": now},
            daemon=True,
        )
        t.start()
    except Exception as e:
        app.logger.warning("scorecard auto sync after lock %s %s failed: %s", kind, pick_date, str(e)[:160])
    return None


def _scorecard_row_dict(row):
    trade_date = row["trade_date"]
    try:
        d = datetime.strptime(trade_date, "%Y-%m-%d")
        date_label = f"{d.month}/{d.day}"
        weekday = "월화수목금토일"[d.weekday()]
    except Exception:
        date_label = trade_date
        weekday = ""
    base_price = row["base_price"]
    target_pct = SCORECARD_TARGET_PCT.get(row["market"], 0.0)
    lower_pct = SCORECARD_LOWER_PCT.get(row["market"], RADAR_STOP_REF_PCT)
    rr_ratio = SCORECARD_RR_RATIO.get(row["market"], _radar_rr_ratio(target_pct))
    target_price = base_price * (1.0 + target_pct / 100.0) if base_price else 0.0
    lower_price = base_price * (1.0 + lower_pct / 100.0) if base_price else 0.0
    peak_pct = round(row["peak_pct"], 2)
    stop_ref = _radar_stop_ref_fields(base_price)
    return {
        "id": row["id"],
        "market": row["market"],
        "dateKst": trade_date,
        "dateLabel": date_label,
        "weekday": weekday,
        "weekLabel": row["week_label"] or _scorecard_week_label(trade_date),
        "symbolName": row["symbol_name"],
        "symbolCode": row["symbol_code"] or "",
        "basePrice": round(row["base_price"], 4),
        "basePriceText": _radar_price_text(row["base_price"]),
        "targetPct": round(target_pct, 2),
        "lowerPct": round(lower_pct, 2),
        "rrRatio": round(rr_ratio, 2),
        "targetPrice": round(target_price, 4),
        "targetPriceText": _radar_price_text(target_price) if target_price else "-",
        "lowerPrice": round(lower_price, 4),
        "lowerPriceText": _radar_price_text(lower_price) if lower_price else "-",
        "peakPrice": round(row["peak_price"], 4),
        "peakPriceText": _radar_price_text(row["peak_price"]),
        "closePrice": round(row["close_price"], 4),
        "closePriceText": _radar_price_text(row["close_price"]),
        "peakPct": peak_pct,
        "closePct": round(row["close_pct"], 2),
        "maxReachPct": peak_pct,
        "maxReachText": _radar_reach_text(peak_pct),
        "entryPrice": round(base_price, 4),
        "entryPriceText": _radar_price_text(base_price) if base_price else "-",
        "stopRefPct": stop_ref["stopRefPct"],
        "stopRefLabel": stop_ref["stopRefLabel"],
        "stopRefPrice": stop_ref["stopRefPrice"],
        "stopRefPriceText": stop_ref["stopRefPriceText"],
        "disclaimerLine": stop_ref["disclaimerLine"],
        "result": row["result"],
        "isDemo": bool(row["is_demo"]),
    }


def _scorecard_summary(items):
    total = len(items)
    hit = sum(1 for x in items if x["result"] == "목표도달")
    flat = sum(1 for x in items if x["result"] == "보합")
    miss = total - hit
    avg_peak = round(sum(x["peakPct"] for x in items) / total, 2) if total else 0.0
    avg_close = round(sum(x["closePct"] for x in items) / total, 2) if total else 0.0
    best = max(items, key=lambda x: x["peakPct"]) if total else None
    return {
        "total": total,
        "hit": hit,
        "flat": flat,
        "miss": miss,
        "winRate": round(hit / total * 100.0, 1) if total else 0.0,
        "avgPeak": avg_peak,
        "avgClose": avg_close,
        "best": ({"symbolName": best["symbolName"], "symbolCode": best["symbolCode"], "dateLabel": best["dateLabel"], "peakPct": best["peakPct"]} if best else None),
    }


def _scorecard_groups(items, period):
    if period == "day":
        groups = []
        by_date = {}
        for it in items:
            by_date.setdefault(it["dateKst"], []).append(it)
        for dstr in sorted(by_date.keys(), reverse=True):
            g = by_date[dstr]
            groups.append({
                "dateKst": dstr,
                "dateLabel": g[0]["dateLabel"],
                "weekday": g[0]["weekday"],
                "weekLabel": g[0]["weekLabel"],
                "summary": _scorecard_summary(g),
                "items": g,
            })
        return groups
    if period == "week":
        groups = []
        by_week = {}
        for it in items:
            by_week.setdefault(it["weekLabel"], []).append(it)
        def wk_key(lbl):
            m = re.search(r"(\d+)\s*주차", lbl or "")
            return int(m.group(1)) if m else 0
        for lbl in sorted(by_week.keys(), key=wk_key):
            g = sorted(by_week[lbl], key=lambda x: (x["dateKst"], x["id"]))
            dates = [x["dateKst"] for x in g]
            rng = f"{g[0]['dateLabel']}~{g[-1]['dateLabel']}" if dates else ""
            groups.append({
                "weekLabel": lbl,
                "rangeLabel": rng,
                "summary": _scorecard_summary(g),
                "items": g,
            })
        return groups
    return []


@app.get("/api/master/radar/scorecard")
def master_radar_scorecard():
    denied = _radar_guard()
    if denied:
        return denied
    return _scorecard_respond()


@app.get("/api/preview/radar/scorecard")
def preview_radar_scorecard():
    denied = _preview_guard()
    if denied:
        return denied
    return _scorecard_respond()


def _scorecard_mask_non_vip(items):
    """비VIP 고객 성적표에서도 날짜별 2·3위 종목명·가격을 평문으로 내려주지 않는다."""
    by_date = {}
    for it in items:
        by_date.setdefault(it.get("dateKst") or "", []).append(it)
    for group in by_date.values():
        for idx, it in enumerate(sorted(group, key=lambda x: x.get("id") or 0), start=1):
            if idx < 2:
                continue
            it["symbolName"] = "VIP 공개"
            it["symbolCode"] = "••••"
            for k in ("basePrice", "targetPrice", "lowerPrice", "peakPrice", "closePrice", "stopRefPrice", "entryPrice"):
                if k in it:
                    it[k] = 0.0
            for k in ("basePriceText", "targetPriceText", "lowerPriceText", "peakPriceText", "closePriceText", "stopRefPriceText", "entryPriceText"):
                if k in it:
                    it[k] = "🔒 VIP"


@app.get("/api/radar/scorecard")
def public_radar_scorecard():
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    is_vip = True if auth.get("role") != "customer" else bool(auth.get("vip"))
    return _scorecard_respond(mask_non_vip=not is_vip)


def _scorecard_respond(mask_non_vip=False):
    market = (request.args.get("market") or "coin").strip().lower()
    if market not in ("coin", "kr"):
        return jsonify(ok=False, error="market은 coin 또는 kr만 가능합니다."), 400
    period = (request.args.get("period") or "day").strip().lower()
    if period not in ("day", "week", "month"):
        period = "day"
    conn = _scorecard_conn()
    try:
        _scorecard_seed_if_empty(conn)
        real_n = conn.execute("SELECT COUNT(*) AS c FROM radar_scorecard WHERE market=? AND is_demo=0", (market,)).fetchone()["c"]
        use_demo = 1 if real_n == 0 else 0
        rows = conn.execute(
            "SELECT * FROM radar_scorecard WHERE market=? AND is_demo=? ORDER BY trade_date DESC, id ASC",
            (market, use_demo),
        ).fetchall()
    finally:
        conn.close()
    items = [_scorecard_row_dict(r) for r in rows]
    if mask_non_vip:
        _scorecard_mask_non_vip(items)
    summary = _scorecard_summary(items)
    month_label = ""
    monthly = None
    if items:
        try:
            ld = datetime.strptime(items[0]["dateKst"], "%Y-%m-%d")
            month_label = f"{ld.year}년 {ld.month}월"
            # 최신 기록이 속한 달의 달력 메타 + 월간 요약(상단 월간 수익률 바 전용)
            ym = f"{ld.year:04d}-{ld.month:02d}"
            m_items = [x for x in items if x["dateKst"].startswith(ym)]
            m_days = _scorecard_groups(m_items, "day")
            first_wd = (datetime(ld.year, ld.month, 1).weekday() + 1) % 7  # JS getDay 기준: 일=0, 월=1 ... 토=6
            monthly = {
                "year": ld.year,
                "month": ld.month,
                "monthLabel": month_label,
                "ym": ym,
                "firstWeekday": first_wd,
                "daysInMonth": calendar.monthrange(ld.year, ld.month)[1],
                "recordedDays": len(m_days),
                "hitDays": sum(1 for g in m_days if g["summary"]["hit"] > 0),
                "total": len(m_items),
                "hit": sum(1 for x in m_items if x["result"] == "목표도달"),
                "miss": sum(1 for x in m_items if x["result"] != "목표도달"),
                "winRate": round(sum(1 for x in m_items if x["result"] == "목표도달") / len(m_items) * 100.0, 1) if m_items else 0.0,
                "avgPeakPct": round(sum(x["peakPct"] for x in m_items) / len(m_items), 2) if m_items else 0.0,
                "avgClosePct": round(sum(x["closePct"] for x in m_items) / len(m_items), 2) if m_items else 0.0,
                "sumClosePct": round(sum(x["closePct"] for x in m_items), 2),
            }
        except Exception:
            month_label = ""
            monthly = None
    return jsonify(
        ok=True,
        market=market,
        marketLabel="국내주식" if market == "kr" else "코인",
        period=period,
        isDemo=bool(use_demo and items),
        demoBadge=SCORECARD_DEMO_BADGE,
        notice=SCORECARD_NOTICE,
        targetPct=SCORECARD_TARGET_PCT.get(market, 10.0),
        lowerPct=SCORECARD_LOWER_PCT.get(market, -5.0),
        rrRatio=SCORECARD_RR_RATIO.get(market, 2.0),
        stopRefPct=RADAR_STOP_REF_PCT,
        stopRefLabel=RADAR_STOP_REF_LABEL,
        disclaimerLine=RADAR_DISCLAIMER_LINE,
        monthLabel=month_label,
        monthly=monthly,
        summary=summary,
        items=items,
        days=_scorecard_groups(items, "day"),
        weeks=_scorecard_groups(items, "week"),
        generatedAtKst=_radar_kst_str(),
    )


@app.post("/api/master/radar/scorecard/sync")
def master_radar_scorecard_sync():
    """MASTER-ONLY: radar_daily_picks → radar_scorecard(is_demo=0) 실제 기록 동기화(백필·수동 재계산).
    body: {date? | dates?, market?, days?(기본 8), dryRun?} — 휴장일·주말은 자동 스킵."""
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    market = str(data.get("market") or "").strip().lower()
    if market and market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    dates = None
    raw_dates = data.get("dates")
    if isinstance(raw_dates, list) and raw_dates:
        dates = []
        for v in raw_dates:
            d = _radar_valid_date(v)
            if not d:
                return jsonify(ok=False, error="dates는 YYYY-MM-DD 배열이어야 합니다."), 400
            dates.append(d)
    elif data.get("date") is not None:
        d = _radar_valid_date(data.get("date"))
        if not d:
            return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
        dates = [d]
    try:
        days = int(data.get("days")) if data.get("days") is not None else 8
    except Exception:
        days = 8
    days = max(1, min(60, days))
    dry_raw = data.get("dryRun")
    if isinstance(dry_raw, str):
        dry_run = dry_raw.strip().lower() in ("1", "true", "yes", "on")
    else:
        dry_run = bool(dry_raw)
    res = _scorecard_sync_from_picks(market=(market or None), dates=dates, days=days, dry_run=dry_run)
    res["dryRun"] = dry_run
    res["market"] = market or "all"
    return jsonify(res)


# ===========================================================================
# MASTER-ONLY QUEST LEVELS (Lv.1~Lv.3: 회원·거래회원·VIP) + 보유 종목 방향성 브리핑 요청
# - 신규 API 3개 모두 첫 줄에서 _radar_guard() (X-Master-Pin == MASTER_PIN) 401 검증
# - 자본시장법 완화: '종목 추천/매매 지시/수익 보장' 표현 없이 '보유 종목 방향성 브리핑 요청'
# - stock_reports 테이블은 이 기능 전용 연결(_report_conn)에서 lazy 생성 (기존 DB 로직 무수정)
# - 원복: 이 커밋을 git revert 1회 하면 기존 화면·API와 무관하게 제거됨
# ===========================================================================
RADAR_QUEST = [
    {"id": "Lv.1", "name": "회원", "condition": "신청하면 열림", "reportLimit": 1,
     "benefit": "오늘 TOP 3 중 1위 1종목 완전 공개 (2·3위 잠금) · 방향성 브리핑 1일 1건",
     "next": "Lv.2", "nextCondition": "거래 시작 회원 · 담당자 문의"},
    {"id": "Lv.2", "name": "거래회원", "condition": "거래 시작 회원 · 담당자 문의", "reportLimit": 2,
     "benefit": "오늘 TOP 3 중 1위 1종목 완전 공개 (2·3위 잠금) + 핸드폰 실시간 알림 ON · 방향성 브리핑 1일 2건",
     "next": "Lv.3", "nextCondition": "핵심 우수 회원 · 담당자 문의"},
    {"id": "Lv.3", "name": "VIP", "condition": "핵심 우수 회원 · 담당자 문의", "reportLimit": 3,
     "benefit": "오늘 TOP 3 전체 종목 완전 공개 · 장전·장마감 이중 알림 · 방향성 브리핑 1일 3건 · 해외선물 전 종목 · 전 분봉 무제한 · VIP 1:1 포지션 진단 최우선 회신 · 대형 지표(CPI·고용·FOMC) 직전 사전 시나리오 경보",
     "benefits": [
         "주식·코인: 오늘 TOP 3 전체 종목 완전 공개 · 장전·장마감 이중 알림 · 방향성 브리핑 1일 3건",
         "해외선물 전 종목 · 전 분봉 무제한",
         "VIP 1:1 포지션 진단 최우선 회신",
         "대형 지표(CPI·고용·FOMC) 직전 사전 시나리오 경보",
     ],
     "next": "", "nextCondition": ""},
]
RADAR_QUEST_BY_ID = {q["id"]: q for q in RADAR_QUEST}
REPORT_STATUSES = ("접수대기", "확인중", "알림완료")
REPORT_DONE_MSG = "접수가 완료되었습니다. 담당 전문가 확인 후 종목의 향후 흐름·시나리오 브리핑을 알림으로 드립니다."
REPORT_DISCLAIMER = "향후 시장 흐름에 대한 참고용 시나리오 브리핑이며, 개별 매매 지시나 투자 자문이 아닙니다. 투자 판단과 책임은 본인에게 있습니다."
REPORT_TABLE_SQL = """
CREATE TABLE IF NOT EXISTS stock_reports (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    market TEXT NOT NULL DEFAULT 'kr',
    symbol_name TEXT NOT NULL,
    avg_price REAL NOT NULL DEFAULT 0,
    qty REAL NOT NULL DEFAULT 0,
    amount REAL NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT '접수대기',
    expert_note TEXT NOT NULL DEFAULT '',
    created_at_kst TEXT NOT NULL,
    date_kst TEXT NOT NULL
)
"""


def _radar_level_id(v, default="Lv.3"):
    """Lv.1(회원)·Lv.2(거래회원)·Lv.3(VIP) 3단계로 정규화.
    예전 Lv.0(체험)이나 범위 밖 값은 회원(Lv.1)으로 클램프, 미지정·미인식 값은 default."""
    if v is None or str(v).strip() == "":
        return default
    s = str(v).strip().lower().replace(" ", "")
    s = s.replace("레벨", "lv").replace("level", "lv")
    m = re.match(r"^lv\.?(\d+)$", s)
    if m:
        n = int(m.group(1))
    elif re.match(r"^\d+$", s):
        n = int(s)
    else:
        alias = {"체험": 1, "입문": 1, "회원": 1, "액티브": 2, "거래회원": 2, "vip": 3}
        if s not in alias:
            return default
        n = alias[s]
    return "Lv." + str(max(1, min(3, n)))


def _report_conn():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    conn.execute(REPORT_TABLE_SQL)
    # 2026-12-23 역할별 종목진단 분리: 고객(owner_uid)·담당 직원(owner_staff) 소유자 컬럼 안전 추가
    cols = [r[1] for r in conn.execute("PRAGMA table_info(stock_reports)").fetchall()]
    if "owner_uid" not in cols:
        conn.execute("ALTER TABLE stock_reports ADD COLUMN owner_uid TEXT NOT NULL DEFAULT ''")
    if "owner_staff" not in cols:
        conn.execute("ALTER TABLE stock_reports ADD COLUMN owner_staff TEXT NOT NULL DEFAULT ''")
    conn.commit()
    return conn


def _report_row_dict(row):
    return {
        "id": row["id"],
        "market": row["market"],
        "marketLabel": "국내주식" if row["market"] == "kr" else "코인",
        "symbolName": row["symbol_name"],
        "avgPrice": row["avg_price"],
        "qty": row["qty"],
        "amount": row["amount"],
        "status": row["status"],
        "expertNote": row["expert_note"] or "",
        "createdAtKst": row["created_at_kst"],
        "dateKst": row["date_kst"],
    }


def _report_next_hint(level_id):
    q = RADAR_QUEST_BY_ID.get(level_id) or {}
    nxt = RADAR_QUEST_BY_ID.get(q.get("next") or "")
    if not nxt:
        return ""
    return f"다음 단계 {nxt['id']}({nxt['name']}: {nxt['condition']}) 달성 시 1일 {nxt['reportLimit']}건으로 늘어납니다."


# ---------------------------------------------------------------------------
# 방향성 브리핑 알림 루프 (마스터 전용)
# - 접수 즉시: 캡틴 개인 텔레그램으로만 알림 (기존 직원/고객 방·대상과 완전 분리)
# - 알림완료: push_subscriptions 의 actor='MASTER' 구독 기기로만 웹푸시
# - 비밀값은 환경변수에서만 읽고 코드/로그/응답에 절대 노출하지 않음
# ---------------------------------------------------------------------------
REPORT_PUSH_DEFAULT_BODY = "요청하신 종목의 향후 흐름·시나리오 브리핑이 등록되었습니다. 눌러서 확인해 주세요."
REPORT_PUSH_TAG_PREFIX = "gsi-brief-"
REPORT_PUSH_URL = "/?tab=radar"


def _master_telegram_creds():
    token = (os.environ.get("TELEGRAM_BOT_TOKEN") or os.environ.get("GSI_TELEGRAM_BOT_TOKEN") or "").strip()
    chat_id = (os.environ.get("MASTER_TELEGRAM_CHAT_ID") or os.environ.get("GSI_MASTER_TELEGRAM_CHAT_ID") or "").strip()
    return token, chat_id


def _master_telegram_status():
    token, chat_id = _master_telegram_creds()
    missing = []
    if not token:
        missing.append("TELEGRAM_BOT_TOKEN")
    if not chat_id:
        missing.append("MASTER_TELEGRAM_CHAT_ID")
    return {"configured": not missing, "missing": missing, "tokenSet": bool(token), "chatIdSet": bool(chat_id)}


def _report_fmt_num(n):
    try:
        f = float(n)
        if f == int(f):
            return f"{int(f):,}"
        return f"{f:,.2f}".rstrip("0").rstrip(".")
    except Exception:
        return str(n)


def _master_telegram_send(text):
    """캡틴 개인 chat_id 로만 전송. (ok, reason) 반환. reason 에는 토큰을 절대 싣지 않는다."""
    token, chat_id = _master_telegram_creds()
    if not token and not chat_id:
        return False, "텔레그램 환경변수 미설정 (TELEGRAM_BOT_TOKEN, MASTER_TELEGRAM_CHAT_ID)"
    if not token:
        return False, "TELEGRAM_BOT_TOKEN 환경변수 미설정"
    if not chat_id:
        return False, "MASTER_TELEGRAM_CHAT_ID 환경변수 미설정"
    try:
        resp = requests.post(
            f"https://api.telegram.org/bot{token}/sendMessage",
            json={"chat_id": chat_id, "text": text, "disable_web_page_preview": True},
            timeout=8,
        )
        try:
            body = resp.json()
        except Exception:
            body = {}
        if resp.status_code == 200 and body.get("ok"):
            return True, "sent"
        desc = str(body.get("description") or "").strip()[:120]
        return False, f"telegram api error ({resp.status_code})" + (f": {desc}" if desc else "")
    except Exception as e:
        # 예외 메시지에는 bot URL(토큰 포함)이 들어갈 수 있으므로 클래스 이름만 남긴다
        return False, f"telegram request failed ({type(e).__name__})"


def _master_telegram_notify_report(item):
    market_label = "국내주식" if item.get("market") == "kr" else "코인"
    note = (item.get("expertNote") or "").strip()
    text = (
        "🔔 [GSI Pro-Desk] 보유 종목 방향성 브리핑 요청 접수\n"
        "\n"
        f"▪ 시장: {market_label}\n"
        f"▪ 종목명: {item.get('symbolName', '')}\n"
        f"▪ 매수가: {_report_fmt_num(item.get('avgPrice'))}\n"
        f"▪ 수량: {_report_fmt_num(item.get('qty'))}\n"
        f"▪ 금액: {_report_fmt_num(item.get('amount'))}\n"
        f"▪ 메모: {note or '없음'}\n"
        f"▪ 요청 ID: #{item.get('id')}\n"
        f"▪ 시각: {item.get('createdAtKst', '')}\n"
        "\n"
        "마스터 확인 큐에서 시나리오 브리핑 작성 후 [알림완료]를 눌러 주세요."
    )
    return _master_telegram_send(text)


def _master_push_devices_count():
    conn = get_db()
    try:
        return conn.execute("SELECT COUNT(*) FROM push_subscriptions WHERE actor='MASTER' AND enabled=1").fetchone()[0]
    finally:
        conn.close()


def _push_master_report_notice(item):
    """알림완료된 브리핑을 마스터(actor='MASTER') 구독 기기로만 웹푸시 발송."""
    out = {"pushAttempted": 0, "pushSent": 0, "pushFailed": 0, "pushReason": ""}
    conn = get_db()
    try:
        subs = conn.execute("SELECT * FROM push_subscriptions WHERE actor='MASTER' AND enabled=1").fetchall()
    finally:
        conn.close()
    if not subs:
        out["pushReason"] = "구독된 마스터 기기 없음"
        return out
    market_label = "국내주식" if item.get("market") == "kr" else "코인"
    title = f"[GSI] {market_label} · {item.get('symbolName', '')} 방향성 브리핑 도착"
    note = (item.get("expertNote") or "").strip()
    body = note[:120] if note else REPORT_PUSH_DEFAULT_BODY
    tag = f"{REPORT_PUSH_TAG_PREFIX}{item.get('id')}"
    for sub in subs:
        out["pushAttempted"] += 1
        try:
            ok, err = send_web_push(sub["sub_json"], title, body, url=REPORT_PUSH_URL, tag=tag)
        except Exception:
            ok, err = False, (None, "exception")
        if ok:
            out["pushSent"] += 1
        else:
            out["pushFailed"] += 1
            if err and err[0] in (404, 410):
                c2 = get_db()
                c2.execute("DELETE FROM push_subscriptions WHERE id=?", (sub["id"],))
                c2.commit()
                c2.close()
    if out["pushSent"] == 0 and out["pushFailed"] > 0:
        out["pushReason"] = "마스터 기기 웹푸시 전송 실패"
    return out


@app.post("/api/master/radar/notify/test")
def master_radar_notify_test():
    denied = _radar_guard()
    if denied:
        return denied
    ok, reason = _master_telegram_send("🔔 [GSI Pro-Desk] 마스터 텔레그램 알림 테스트 발송입니다.")
    st = _master_telegram_status()
    return jsonify(
        ok=True, telegramNotified=ok, telegramReason=reason,
        telegramConfigured=st["configured"], telegramMissing=st["missing"],
        masterPushDevices=_master_push_devices_count(),
    )


def _alert_push_meta_items(market):
    """공개 알림(장전 시황·TOP 3)에 포함된 종목 목록을 메타로 확보 — 비VIP 고객 마스킹용.
    우선순위: 오늘 고정 픽(radar_daily_picks) → 실시간 레이더 캐시(RADAR_CACHE)."""
    kinds = ["kr", "coin"] if market in ("both", "system") else ([market] if market in ("kr", "coin") else [])
    items = []
    for k in kinds:
        try:
            row = _radar_locked_picks_row(k)
            if row:
                for it in json.loads(row["items_json"] or "[]"):
                    items.append({
                        "market": k, "rank": it.get("rank"), "name": it.get("name"),
                        "code": it.get("code"), "refPriceText": it.get("refPriceText"),
                    })
                continue
        except Exception:
            pass
        try:
            with RADAR_CACHE_LOCK:
                cached = RADAR_CACHE.get(f"{k}:day")
            if cached and cached.get("payload"):
                for it in (cached["payload"].get("items") or []):
                    items.append({
                        "market": k, "rank": it.get("rank"), "name": it.get("name"),
                        "code": it.get("code"), "priceText": it.get("priceText"),
                        "basePriceText": it.get("basePriceText"),
                    })
        except Exception:
            pass
    return items


@app.post("/api/master/radar/alert/push")
def master_radar_alert_push():
    """마스터 전용 동시 알림: 웹푸시(actor='MASTER' 기기 전체) + 캡틴 텔레그램.
    요청 하나로 두 알림을 함께 발송한다. (기존 UI·기능 변경 없음, 순수 추가)
    body: title(필수), body(필수), url, tag, sendTelegram, telegramText
    """
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    title = _radar_sanitize_copy(str(data.get("title") or "").strip())[:120]
    body = _radar_sanitize_copy(str(data.get("body") or "").strip())
    if not title or not body:
        return jsonify(ok=False, error="title과 body는 필수입니다."), 400
    url = str(data.get("url") or "/").strip() or "/"
    tag = str(data.get("tag") or "gsi-radar-top3").strip()[:120] or "gsi-radar-top3"
    market_raw = str(data.get("market") or "").strip().lower()
    if market_raw in ("kr", "국내주식", "주식", "stock"):
        market = "kr"
    elif market_raw in ("coin", "코인", "crypto"):
        market = "coin"
    elif market_raw in ("", "both", "all"):
        market = "both"
    else:
        return jsonify(ok=False, error="market은 kr, coin, both 중 하나여야 합니다."), 400
    push_body = body[:160]
    # 하단 1줄 면책 문구: 웹푸시 본문에 자리가 있으면 함께 붙이고(160자 유지), 텔레그램 본문에는 항상 보장한다.
    if len(push_body) + 1 + len(RADAR_DISCLAIMER_LINE) <= 160:
        push_body = _radar_append_disclaimer(push_body)
    tg_body = body[:1000]
    send_tg_raw = data.get("sendTelegram", True)
    if isinstance(send_tg_raw, str):
        send_tg = send_tg_raw.strip().lower() not in ("0", "false", "no", "off", "")
    else:
        send_tg = bool(send_tg_raw)
    tg_text_raw = data.get("telegramText")
    if isinstance(tg_text_raw, str) and tg_text_raw.strip():
        tg_text = _radar_sanitize_copy(tg_text_raw.strip())
    else:
        tg_text = f"{title}\n\n{tg_body}"
    tg_text = _radar_append_disclaimer(tg_text, limit=4000)

    out = {"pushAttempted": 0, "pushSent": 0, "pushFailed": 0, "pushReason": ""}
    # 마스터 동시 알림 호출(장전 시황·TOP 3 등)은 기본 public 적재 · audience="master" 지정 시 마스터에게만 적재한다.
    # 비VIP 고객에게는 2·3위 잠금 종목이 마스킹되도록 meta(종목 목록)를 함께 저장한다.
    meta_items = data.get("items")
    if not (isinstance(meta_items, list) and meta_items):
        meta_items = _alert_push_meta_items(market)
    # 기본은 기존처럼 전 직원·전 활성 고객 사서함 공개(public).
    # 컬쳐캐피탈 VIP 분석카드 알림처럼 마스터 전용으로 적재하려면 audience="master" 를 보낸다.
    audience_raw = str(data.get("audience") or "public").strip().lower()
    if audience_raw not in ("master", "public", "staff", "direct"):
        audience_raw = "public"
    _master_alert_inbox_add(
        market, title, tg_body, url=url, tag=tag,
        audience=audience_raw, meta={"items": meta_items[:10] if isinstance(meta_items, list) else []},
    )
    if market == "kr":
        sub_where = "actor='MASTER' AND enabled=1 AND COALESCE(kr_enabled,1)=1"
    elif market == "coin":
        sub_where = "actor='MASTER' AND enabled=1 AND COALESCE(coin_enabled,1)=1"
    else:
        sub_where = "actor='MASTER' AND enabled=1 AND (COALESCE(kr_enabled,1)=1 OR COALESCE(coin_enabled,1)=1)"
    conn = get_db()
    try:
        subs = conn.execute(f"SELECT * FROM push_subscriptions WHERE {sub_where}").fetchall()
        enabled_master = conn.execute("SELECT COUNT(*) FROM push_subscriptions WHERE actor='MASTER' AND enabled=1").fetchone()[0]
    finally:
        conn.close()
    if not subs:
        out["pushReason"] = "구독된 마스터 기기 없음" if enabled_master == 0 else "해당 시장 알림이 꺼진 마스터 기기뿐임"
    for sub in subs:
        out["pushAttempted"] += 1
        try:
            ok_push, err = send_web_push(sub["sub_json"], title, push_body, url=url, tag=tag)
        except Exception:
            ok_push, err = False, (None, "exception")
        if ok_push:
            out["pushSent"] += 1
        else:
            out["pushFailed"] += 1
            if err and err[0] in (404, 410):
                c2 = get_db()
                c2.execute("DELETE FROM push_subscriptions WHERE id=?", (sub["id"],))
                c2.commit()
                c2.close()
    if out["pushSent"] == 0 and out["pushFailed"] > 0:
        out["pushReason"] = "마스터 기기 웹푸시 전송 실패"

    telegram_notified = False
    telegram_reason = "sendTelegram=false"
    if send_tg:
        try:
            telegram_notified, telegram_reason = _master_telegram_send(tg_text)
        except Exception:
            telegram_notified, telegram_reason = False, "telegram exception"

    return jsonify(
        ok=True,
        market=market,
        pushAttempted=out["pushAttempted"],
        pushSent=out["pushSent"],
        pushFailed=out["pushFailed"],
        pushReason=out["pushReason"],
        telegramNotified=telegram_notified,
        telegramReason=telegram_reason,
        masterPushDevices=_master_push_devices_count(),
    )


# ---------------------------------------------------------------------------
# 마스터 전용 알림함 API (모두 _radar_guard() 401 전용)
# - GET  /api/master/alerts?market=all|kr|coin|futures&limit=50
# - POST /api/master/alerts/read  {id} 또는 {all:true, market?:kr|coin|futures}
# ---------------------------------------------------------------------------
@app.get("/api/master/alerts")
def master_alerts_list():
    denied = _radar_guard()
    if denied:
        return denied
    market = (request.args.get("market") or "all").strip().lower()
    if market not in ("all", "kr", "coin", "futures", "system"):
        return jsonify(ok=False, error="market은 all, kr, coin, futures 중 하나여야 합니다."), 400
    try:
        limit = int(request.args.get("limit") or 50)
    except Exception:
        limit = 50
    limit = max(1, min(limit, 200))
    conn = get_db()
    try:
        unread_total, by_market = _master_alert_counts(conn)
        if market == "all":
            rows = conn.execute(
                "SELECT * FROM master_alert_inbox WHERE COALESCE(audience,'master') != 'direct' ORDER BY id DESC LIMIT ?", (limit,)
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT * FROM master_alert_inbox WHERE market=? AND COALESCE(audience,'master') != 'direct' ORDER BY id DESC LIMIT ?",
                (market, limit),
            ).fetchall()
    finally:
        conn.close()
    items = [
        {
            "id": r["id"],
            "market": r["market"],
            "title": r["title"],
            "body": r["body"],
            "url": r["url"] or "/",
            "tag": r["tag"] or "",
            "isRead": bool(r["is_read"]),
            "createdAt": r["created_at"],
        }
        for r in rows
    ]
    return jsonify(ok=True, unreadCount=unread_total, unreadByMarket=by_market, items=items)


@app.post("/api/master/alerts/read")
def master_alerts_read():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    read_all = bool(data.get("all"))
    read_market = str(data.get("market") or "").strip().lower()
    if read_all:
        if read_market and read_market not in ("all", "kr", "coin", "futures", "system"):
            return jsonify(ok=False, error="market은 all, kr, coin, futures 중 하나여야 합니다."), 400
    elif data.get("id") is None:
        return jsonify(ok=False, error="id 또는 all:true 가 필요합니다."), 400
    else:
        try:
            alert_id = int(data.get("id"))
        except Exception:
            return jsonify(ok=False, error="id가 올바르지 않습니다."), 400
    conn = get_db()
    try:
        if read_all:
            if read_market and read_market != "all":
                conn.execute("UPDATE master_alert_inbox SET is_read=1 WHERE is_read=0 AND market=?", (read_market,))
            else:
                conn.execute("UPDATE master_alert_inbox SET is_read=1 WHERE is_read=0")
            conn.commit()
        else:
            row = conn.execute("SELECT id FROM master_alert_inbox WHERE id=?", (alert_id,)).fetchone()
            if not row:
                return jsonify(ok=False, error="해당 알림을 찾을 수 없습니다."), 404
            conn.execute("UPDATE master_alert_inbox SET is_read=1 WHERE id=?", (alert_id,))
            conn.commit()
        unread_total, by_market = _master_alert_counts(conn)
    finally:
        conn.close()
    return jsonify(ok=True, unreadCount=unread_total, unreadByMarket=by_market)


# ---------------------------------------------------------------------------
# MASTER-ONLY 사서함 정리 API (휴장일 등 잘못 적재된 날짜분만 삭제 · 2026-12-25)
# - 둘 다 _radar_guard() 401 전용. UI 변경 없음(운영 정리용 API).
# - GET  /api/master/alerts/by-date?date=YYYY-MM-DD[&market=all|kr|coin|futures|system][&audience=...]
#        : 해당 KST 날짜(substr(created_at,1,10))의 사서함 알림 전 audience 목록
# - POST /api/master/alerts/delete {date(필수), ids?, market?, audience?, dryRun?}
#        : date 에 속한 행만 삭제(ids 지정 시 추가로 그 id 들만). alert_reads 도 함께 정리.
# - date 는 필수이며 다른 날짜 행은 조건상 절대 대상이 되지 않는다.
# ---------------------------------------------------------------------------
MASTER_ALERT_AUDIENCES = ("master", "public", "staff", "direct")


def _master_alert_cleanup_items(rows):
    return [
        {
            "id": r["id"],
            "market": r["market"],
            "title": r["title"],
            "body": r["body"],
            "url": r["url"] or "/",
            "tag": r["tag"] or "",
            "audience": (r["audience"] if "audience" in r.keys() else "master") or "master",
            "targetUid": (r["target_uid"] if "target_uid" in r.keys() else "") or "",
            "isRead": bool(r["is_read"]),
            "createdAt": r["created_at"],
        }
        for r in rows
    ]


@app.get("/api/master/alerts/by-date")
def master_alerts_by_date():
    denied = _radar_guard()
    if denied:
        return denied
    date_kst = _radar_valid_date(request.args.get("date"))
    if not date_kst:
        return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    market = (request.args.get("market") or "all").strip().lower()
    if market not in ("all", "kr", "coin", "futures", "system"):
        return jsonify(ok=False, error="market은 all, kr, coin, futures, system 중 하나여야 합니다."), 400
    audience = (request.args.get("audience") or "all").strip().lower()
    if audience != "all" and audience not in MASTER_ALERT_AUDIENCES:
        return jsonify(ok=False, error="audience는 all, master, public, staff, direct 중 하나여야 합니다."), 400
    try:
        limit = int(request.args.get("limit") or 200)
    except Exception:
        limit = 200
    limit = max(1, min(limit, 500))
    where = "substr(created_at,1,10)=?"
    params = [date_kst]
    if market != "all":
        where += " AND market=?"
        params.append(market)
    if audience != "all":
        where += " AND COALESCE(audience,'master')=?"
        params.append(audience)
    conn = get_db()
    try:
        total = conn.execute(f"SELECT COUNT(*) FROM master_alert_inbox WHERE {where}", tuple(params)).fetchone()[0]
        rows = conn.execute(
            f"SELECT * FROM master_alert_inbox WHERE {where} ORDER BY id ASC LIMIT ?", (*params, limit)
        ).fetchall()
        by_audience = {}
        for rr in conn.execute(
            f"SELECT COALESCE(audience,'master') AS a, COUNT(*) AS c FROM master_alert_inbox WHERE {where} GROUP BY a",
            tuple(params),
        ).fetchall():
            by_audience[rr["a"]] = rr["c"]
    finally:
        conn.close()
    items = _master_alert_cleanup_items(rows)
    return jsonify(
        ok=True, date=date_kst, market=market, audience=audience,
        total=total, count=len(items), byAudience=by_audience, items=items,
    )


@app.post("/api/master/alerts/delete")
def master_alerts_delete():
    """날짜(YYYY-MM-DD · KST) 사서함 알림 삭제 — 마스터 전용.
    body: {date(필수), ids?([int] · 있으면 그 id 중 date 에 속한 행만), market?, audience?, dryRun?}
    - created_at 의 KST 날짜가 date 인 행만 삭제한다. 다른 날짜는 조건상 대상이 되지 않는다.
    - 삭제한 알림의 alert_reads(역할별 읽음 기록)도 같은 트랜잭션에서 함께 지운다.
    - dryRun: true 면 삭제하지 않고 대상 목록만 반환.
    """
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    date_kst = _radar_valid_date(data.get("date"))
    if not date_kst:
        return jsonify(ok=False, error="date는 YYYY-MM-DD 형식이어야 합니다."), 400
    market = str(data.get("market") or "all").strip().lower()
    if market not in ("all", "kr", "coin", "futures", "system"):
        return jsonify(ok=False, error="market은 all, kr, coin, futures, system 중 하나여야 합니다."), 400
    audience = str(data.get("audience") or "all").strip().lower()
    if audience != "all" and audience not in MASTER_ALERT_AUDIENCES:
        return jsonify(ok=False, error="audience는 all, master, public, staff, direct 중 하나여야 합니다."), 400
    id_list = None
    if data.get("ids") is not None:
        raw_ids = data.get("ids")
        if not isinstance(raw_ids, list) or not raw_ids:
            return jsonify(ok=False, error="ids는 비어 있지 않은 id 배열이어야 합니다."), 400
        id_list = []
        for x in raw_ids:
            try:
                id_list.append(int(x))
            except Exception:
                return jsonify(ok=False, error="ids에 올바르지 않은 값이 있습니다."), 400
    dry_raw = data.get("dryRun")
    if isinstance(dry_raw, str):
        dry_run = dry_raw.strip().lower() in ("1", "true", "yes", "on")
    else:
        dry_run = bool(dry_raw)
    where = "substr(created_at,1,10)=?"
    params = [date_kst]
    if id_list:
        where += " AND id IN (" + ",".join("?" for _ in id_list) + ")"
        params.extend(id_list)
    if market != "all":
        where += " AND market=?"
        params.append(market)
    if audience != "all":
        where += " AND COALESCE(audience,'master')=?"
        params.append(audience)
    conn = get_db()
    try:
        rows = conn.execute(
            f"SELECT * FROM master_alert_inbox WHERE {where} ORDER BY id ASC", tuple(params)
        ).fetchall()
        targets = _master_alert_cleanup_items(rows)
        deleted_reads = 0
        if rows and not dry_run:
            target_ids = [r["id"] for r in rows]
            qmarks = ",".join("?" for _ in target_ids)
            conn.execute(f"DELETE FROM master_alert_inbox WHERE id IN ({qmarks})", target_ids)
            try:
                cur = conn.execute(f"DELETE FROM alert_reads WHERE alert_id IN ({qmarks})", target_ids)
                deleted_reads = cur.rowcount if cur.rowcount and cur.rowcount > 0 else 0
            except Exception:
                deleted_reads = 0
            conn.commit()
        remaining = conn.execute(
            "SELECT COUNT(*) FROM master_alert_inbox WHERE substr(created_at,1,10)=?", (date_kst,)
        ).fetchone()[0]
    finally:
        conn.close()
    return jsonify(
        ok=True, date=date_kst, market=market, audience=audience, dryRun=dry_run,
        deleted=(not dry_run), deletedCount=(0 if dry_run else len(targets)),
        deletedReads=(0 if dry_run else deleted_reads), targets=targets, remaining=remaining,
    )


# ---------------------------------------------------------------------------
# 마스터 전용 시장별 웹푸시 설정 (국내주식 / 코인 토글)
# - _radar_guard() 401 전용. 직원·고객·프리뷰 접근 불가.
# - push_subscriptions 의 actor='MASTER' 기기별 kr_enabled / coin_enabled 값만 관리
# ---------------------------------------------------------------------------
def _master_push_prefs_response(endpoint):
    conn = get_db()
    try:
        row = None
        if endpoint:
            row = conn.execute(
                "SELECT id, COALESCE(kr_enabled,1) AS kr_enabled, COALESCE(coin_enabled,1) AS coin_enabled "
                "FROM push_subscriptions WHERE endpoint=? AND actor='MASTER' AND enabled=1",
                (endpoint,),
            ).fetchone()
        total = conn.execute("SELECT COUNT(*) FROM push_subscriptions WHERE actor='MASTER' AND enabled=1").fetchone()[0]
    finally:
        conn.close()
    return jsonify(
        ok=True,
        registered=row is not None,
        krEnabled=bool(row["kr_enabled"]) if row is not None else False,
        coinEnabled=bool(row["coin_enabled"]) if row is not None else False,
        totalMasterDevices=total,
    )


@app.get("/api/master/push/prefs")
def master_push_prefs_get():
    denied = _radar_guard()
    if denied:
        return denied
    endpoint = (request.args.get("endpoint") or "").strip()
    return _master_push_prefs_response(endpoint)


@app.post("/api/master/push/prefs")
def master_push_prefs_post():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    sub = data.get("subscription") if isinstance(data.get("subscription"), dict) else (data.get("sub") if isinstance(data.get("sub"), dict) else {})
    endpoint = str(data.get("endpoint") or sub.get("endpoint") or "").strip()
    if not endpoint:
        return jsonify(ok=False, error="기기 구독 정보(endpoint)가 필요합니다."), 400
    conn = get_db()
    try:
        row = conn.execute(
            "SELECT id, actor, enabled, COALESCE(kr_enabled,1) AS kr_enabled, COALESCE(coin_enabled,1) AS coin_enabled "
            "FROM push_subscriptions WHERE endpoint=?",
            (endpoint,),
        ).fetchone()
        kr_new = int(row["kr_enabled"]) if row is not None else 1
        coin_new = int(row["coin_enabled"]) if row is not None else 1
        if data.get("krEnabled") is not None:
            kr_new = 1 if bool(data.get("krEnabled")) else 0
        if data.get("coinEnabled") is not None:
            coin_new = 1 if bool(data.get("coinEnabled")) else 0
        now_str = datetime.now(KST).strftime("%Y-%m-%d %H:%M")
        if row is not None:
            if row["actor"] != "MASTER":
                return jsonify(ok=False, error="마스터 계정의 알림 기기만 설정할 수 있습니다."), 403
            # 국내주식/코인 중 하나라도 켜는 저장이면, 이전에 전체 해제(enabled=0)된 기기도 되살림.
            # 해외선물 설정(futures_enabled)은 건드리지 않는다.
            revive = bool(kr_new or coin_new)
            if sub.get("endpoint"):
                if revive:
                    conn.execute(
                        "UPDATE push_subscriptions SET sub_json=?, kr_enabled=?, coin_enabled=?, enabled=1 WHERE id=?",
                        (json.dumps(sub, ensure_ascii=False), kr_new, coin_new, row["id"]),
                    )
                else:
                    conn.execute(
                        "UPDATE push_subscriptions SET sub_json=?, kr_enabled=?, coin_enabled=? WHERE id=?",
                        (json.dumps(sub, ensure_ascii=False), kr_new, coin_new, row["id"]),
                    )
            else:
                if revive:
                    conn.execute(
                        "UPDATE push_subscriptions SET kr_enabled=?, coin_enabled=?, enabled=1 WHERE id=?",
                        (kr_new, coin_new, row["id"]),
                    )
                else:
                    conn.execute(
                        "UPDATE push_subscriptions SET kr_enabled=?, coin_enabled=? WHERE id=?",
                        (kr_new, coin_new, row["id"]),
                    )
        else:
            if not sub.get("endpoint"):
                return jsonify(ok=False, error="먼저 이 기기를 알림 기기로 등록해 주세요. (구독 정보 없음)"), 400
            sym = str(data.get("sym") or "US100").strip() or "US100"
            tf = str(data.get("tf") or "ALL").strip() or "ALL"
            preset = str(data.get("preset") or "jeju04_bb60_macd").strip() or "jeju04_bb60_macd"
            conn.execute(
                "INSERT INTO push_subscriptions (actor, endpoint, sub_json, sym, tf, preset, enabled, kr_enabled, coin_enabled, created_at) "
                "VALUES ('MASTER', ?, ?, ?, ?, ?, 1, ?, ?, ?)",
                (endpoint, json.dumps(sub, ensure_ascii=False), sym, tf, preset, kr_new, coin_new, now_str),
            )
        conn.commit()
    finally:
        conn.close()
    return _master_push_prefs_response(endpoint)


@app.post("/api/master/radar/report")
def master_radar_report_create():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    market_raw = str(data.get("market") or "").strip().lower()
    if market_raw in ("kr", "국내주식", "주식", "stock"):
        market = "kr"
    elif market_raw in ("coin", "코인", "crypto"):
        market = "coin"
    else:
        return jsonify(ok=False, error="시장은 국내주식(kr) 또는 코인(coin) 중에서 선택해 주세요."), 400
    name = str(data.get("symbol_name") if data.get("symbol_name") is not None else (data.get("symbolName") or "")).strip()
    if not name:
        return jsonify(ok=False, error="종목명을 입력해 주세요."), 400
    if len(name) > 60:
        return jsonify(ok=False, error="종목명은 60자 이하로 입력해 주세요."), 400
    avg = _radar_num(data.get("avg_price") if data.get("avg_price") is not None else data.get("avgPrice"))
    qty = _radar_num(data.get("qty"))
    amount = _radar_num(data.get("amount"))
    if avg is None or avg <= 0:
        return jsonify(ok=False, error="매수가는 0보다 큰 숫자로 입력해 주세요."), 400
    if qty is None or qty <= 0:
        return jsonify(ok=False, error="수량은 0보다 큰 숫자로 입력해 주세요."), 400
    if amount is None or amount <= 0:
        amount = avg * qty
    avg = round(avg, 4)
    qty = round(qty, 4)
    amount = round(amount, 2)
    level_id = _radar_level_id(
        data.get("simulatedLevel") if data.get("simulatedLevel") is not None else data.get("level"),
        default="Lv.3",
    )
    level = RADAR_QUEST_BY_ID[level_id]
    limit = int(level["reportLimit"])
    now = datetime.now(KST)
    date_kst = now.strftime("%Y-%m-%d")
    created_at = now.strftime("%Y-%m-%d %H:%M:%S KST")
    conn = _report_conn()
    try:
        used = conn.execute("SELECT COUNT(*) FROM stock_reports WHERE date_kst = ?", (date_kst,)).fetchone()[0]
        if used >= limit:
            return jsonify(
                ok=False, code="daily_limit", level=level_id, limit=limit, used=used, remaining=0,
                error=f"오늘 방향성 브리핑 요청 한도({limit}건)를 모두 사용했습니다. " + _report_next_hint(level_id),
            ), 429
        cur = conn.execute(
            "INSERT INTO stock_reports (market, symbol_name, avg_price, qty, amount, status, expert_note, created_at_kst, date_kst) "
            "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (market, name, avg, qty, amount, REPORT_STATUSES[0], "", created_at, date_kst),
        )
        conn.commit()
        row = conn.execute("SELECT * FROM stock_reports WHERE id = ?", (cur.lastrowid,)).fetchone()
        used_after = used + 1
        item = _report_row_dict(row)
    finally:
        conn.close()
    tg_ok, tg_reason = _master_telegram_notify_report(item)
    return jsonify(
        ok=True, message=REPORT_DONE_MSG, item=item,
        level=level_id, limit=limit, used=used_after, remaining=max(0, limit - used_after),
        todayCount=used_after, dateKst=date_kst, disclaimer=REPORT_DISCLAIMER,
        telegramNotified=tg_ok, telegramReason=tg_reason,
    )


@app.get("/api/master/radar/reports")
def master_radar_reports():
    denied = _radar_guard()
    if denied:
        return denied
    level_id = _radar_level_id(request.args.get("simulatedLevel"), default="Lv.3")
    limit = int(RADAR_QUEST_BY_ID[level_id]["reportLimit"])
    now = datetime.now(KST)
    date_kst = now.strftime("%Y-%m-%d")
    conn = _report_conn()
    try:
        rows = conn.execute("SELECT * FROM stock_reports ORDER BY id DESC LIMIT 30").fetchall()
        today_count = conn.execute("SELECT COUNT(*) FROM stock_reports WHERE date_kst = ?", (date_kst,)).fetchone()[0]
        total = conn.execute("SELECT COUNT(*) FROM stock_reports").fetchone()[0]
        counts = {s: 0 for s in REPORT_STATUSES}
        for r in conn.execute("SELECT status, COUNT(*) AS c FROM stock_reports GROUP BY status").fetchall():
            if r["status"] in counts:
                counts[r["status"]] = r["c"]
    finally:
        conn.close()
    tg = _master_telegram_status()
    return jsonify(
        ok=True, items=[_report_row_dict(r) for r in rows], total=total, todayCount=today_count,
        dateKst=date_kst, counts=counts, statuses=list(REPORT_STATUSES),
        level=level_id, limit=limit, remaining=max(0, limit - today_count),
        levels=RADAR_QUEST, disclaimer=REPORT_DISCLAIMER, message=REPORT_DONE_MSG,
        telegramConfigured=tg["configured"], telegramMissing=tg["missing"],
        masterPushDevices=_master_push_devices_count(), pushDefaultBody=REPORT_PUSH_DEFAULT_BODY,
    )


@app.post("/api/master/radar/report/status")
def master_radar_report_status():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    try:
        rid = int(data.get("id"))
    except Exception:
        return jsonify(ok=False, error="상태를 변경할 방향성 브리핑 id가 필요합니다."), 400
    status = str(data.get("status") or "").strip()
    if status not in REPORT_STATUSES:
        return jsonify(ok=False, error="상태는 접수대기 / 확인중 / 알림완료 중 하나여야 합니다."), 400
    has_note = ("expert_note" in data) or ("expertNote" in data)
    note_raw = data.get("expert_note") if "expert_note" in data else data.get("expertNote")
    note = str(note_raw or "").strip()[:500]
    conn = _report_conn()
    try:
        row = conn.execute("SELECT * FROM stock_reports WHERE id = ?", (rid,)).fetchone()
        if not row:
            return jsonify(ok=False, error="해당 방향성 브리핑 요청을 찾을 수 없습니다."), 404
        prev_status = row["status"]
        if has_note:
            conn.execute("UPDATE stock_reports SET status = ?, expert_note = ? WHERE id = ?", (status, note, rid))
        else:
            conn.execute("UPDATE stock_reports SET status = ? WHERE id = ?", (status, rid))
        conn.commit()
        row = conn.execute("SELECT * FROM stock_reports WHERE id = ?", (rid,)).fetchone()
    finally:
        conn.close()
    item = _report_row_dict(row)
    # 고객이 접수한 진단 요청이 알림완료되면 그 고객 사서함(direct)으로 1건 적재 (다른 고객에는 절대 비노출)
    if status == "알림완료" and prev_status != "알림완료":
        try:
            owner_uid_val = (row["owner_uid"] or "").strip() if "owner_uid" in row.keys() else ""
            if owner_uid_val:
                note_txt = (row["expert_note"] or "").strip()
                _master_alert_inbox_add(
                    "system",
                    f"📊 종목진단 결과 도착 · {row['symbol_name']}",
                    note_txt[:900] or "요청하신 종목의 전문가 시나리오 브리핑이 등록되었습니다. 사서함에서 확인해 주세요.",
                    url="/", tag=f"gsi-diag-{rid}", audience="direct", target_uid=owner_uid_val,
                )
        except Exception:
            pass
    push_info = {"pushAttempted": 0, "pushSent": 0, "pushFailed": 0, "pushReason": ""}
    if status == "알림완료":
        force_push = bool(data.get("force_push") or data.get("forcePush") or data.get("resend_push"))
        if prev_status == "알림완료" and not force_push:
            push_info["pushReason"] = "이미 알림완료 처리된 요청 (중복 발송 생략 · force_push=1로 재발송)"
        else:
            push_info = _push_master_report_notice(item)
    return jsonify(ok=True, message="상태가 변경되었습니다.", item=item, **push_info)


@app.post("/api/master/radar/report/delete")
def master_radar_report_delete():
    denied = _radar_guard()
    if denied:
        return denied
    data = request.get_json(silent=True) or {}
    try:
        rid = int(data.get("id"))
    except Exception:
        return jsonify(ok=False, error="삭제할 방향성 브리핑 id가 필요합니다."), 400
    conn = _report_conn()
    try:
        row = conn.execute("SELECT id FROM stock_reports WHERE id = ?", (rid,)).fetchone()
        if not row:
            return jsonify(ok=False, error="해당 방향성 브리핑 요청을 찾을 수 없습니다."), 404
        conn.execute("DELETE FROM stock_reports WHERE id = ?", (rid,))
        conn.commit()
    finally:
        conn.close()
    return jsonify(ok=True, message="요청이 삭제되었습니다.", deleted=rid)


# ============================================================================
# 역할별 사서함(📬) · 종목진단(📊) — MASTER / STAFF / 활성 CUSTOMER 분리
# - 기존 /api/master/* 엔드포인트는 마스터 전용 그대로 유지 (기존 UI·보안 테스트 불변)
# - 직원·고객은 아래 역할별 엔드포인트를 사용한다.
#   1) 사서함(고객): 공개(public) 알림 + 본인에게 지정된(direct, target_uid==uid) 알림만.
#      다른 고객의 UID/진단/메시지·마스터 전용(master: IB/DB 로그·해외선물 타점 등) 알림 절대 비노출.
#      비VIP 고객에게는 2·3위 잠금 종목(이름·코드·가격문)이 본문에 남지 않도록 마스킹.
#   2) 사서함(직원): 공개(public) + staff 공개 알림만 (다른 팀 고객의 direct 알림·마스터 전용 비노출).
#   3) 종목진단(고객): 본인(owner_uid==uid) 요청 내역만 조회·접수. 관리(상태 변경·메모·삭제) 불가.
#      일일 한도는 서버 DB 랏수 기준: 회원(Lv.1) 1회 / 거래회원(curLots>0, Lv.2) 2회 / VIP(100랏+, Lv.3) 3회.
#   4) 종목진단(직원): owner_staff == 직원ID 로만 범위 제한(다른 팀 고객 리드 비노출).
# ============================================================================

def _inbox_actor_key(auth):
    role = auth.get("role")
    if role == "customer":
        return "CUST:" + str(auth.get("uid") or "")
    if role == "staff":
        return "STAFF:" + str(auth.get("staffId") or "")
    return "MASTER"


def _inbox_visibility(auth, market="all"):
    role = auth.get("role")
    if role == "customer":
        where = "(COALESCE(audience,'master') = 'public' OR (COALESCE(audience,'master') = 'direct' AND target_uid = ?))"
        params = [auth.get("uid") or ""]
    elif role == "staff":
        where = "COALESCE(audience,'master') IN ('public','staff')"
        params = []
    else:
        where = "COALESCE(audience,'master') != 'direct'"
        params = []
    if market and market != "all":
        where += " AND market = ?"
        params.append(market)
    return where, params


def _inbox_unread_counts(conn, where, params, actor):
    unread_total = conn.execute(
        f"SELECT COUNT(*) FROM master_alert_inbox WHERE {where} AND NOT EXISTS "
        "(SELECT 1 FROM alert_reads r WHERE r.actor = ? AND r.alert_id = master_alert_inbox.id)",
        (*params, actor),
    ).fetchone()[0]
    by = {"kr": 0, "coin": 0, "futures": 0, "system": 0}
    for row in conn.execute(
        f"SELECT market, COUNT(*) AS c FROM master_alert_inbox WHERE {where} AND NOT EXISTS "
        "(SELECT 1 FROM alert_reads r WHERE r.actor = ? AND r.alert_id = master_alert_inbox.id) GROUP BY market",
        (*params, actor),
    ).fetchall():
        by[row["market"]] = row["c"]
    return unread_total, by


def _inbox_mask_targets_for_customer(rows):
    """비VIP 고객 사서함에서 마스킹할 2·3위 잠금 종목(이름·코드·가격문) 목록."""
    targets = set()
    for kind in ("kr", "coin"):
        try:
            row = _radar_locked_picks_row(kind)
            if row:
                for it in json.loads(row["items_json"] or "[]"):
                    if int(it.get("rank") or 0) == 1:
                        continue
                    for k in ("name", "code", "refPriceText"):
                        v = it.get(k)
                        if v:
                            targets.add(str(v))
        except Exception:
            pass
        try:
            with RADAR_CACHE_LOCK:
                cached = RADAR_CACHE.get(f"{kind}:day")
            if cached and cached.get("payload"):
                for it in (cached["payload"].get("items") or []):
                    if int(it.get("rank") or 0) == 1:
                        continue
                    for k in ("name", "code", "priceText", "basePriceText", "peakPriceText"):
                        v = it.get(k)
                        if v:
                            targets.add(str(v))
        except Exception:
            pass
    for r in rows or []:
        try:
            meta = json.loads(r["meta_json"] or "{}")
        except Exception:
            meta = {}
        for it in (meta.get("items") or []):
            try:
                rk = int(it.get("rank") or 0)
            except Exception:
                rk = 0
            if rk == 1:
                continue
            for k in ("name", "code", "refPriceText", "priceText", "basePriceText"):
                v = it.get(k)
                if v:
                    targets.add(str(v))
    return sorted([t for t in targets if t and len(t) >= 2], key=len, reverse=True)


def _mask_inbox_text(text, targets):
    out = str(text or "")
    for t in targets or []:
        if t and len(t) >= 2:
            out = out.replace(t, "🔒 VIP 공개")
    return out


@app.get("/api/inbox/alerts")
def inbox_alerts_list():
    """직원·고객용 역할별 사서함 조회 (마스터는 /api/master/alerts 유지)."""
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    if role == "master":
        return jsonify(ok=False, error="마스터는 마스터 알림함 API를 사용해 주세요."), 400
    market = (request.args.get("market") or "all").strip().lower()
    if market not in ("all", "kr", "coin", "futures", "system"):
        return jsonify(ok=False, error="market은 all, kr, coin, futures 중 하나여야 합니다."), 400
    try:
        limit = int(request.args.get("limit") or 50)
    except Exception:
        limit = 50
    limit = max(1, min(limit, 200))
    actor = _inbox_actor_key(auth)
    conn = get_db()
    try:
        where, params = _inbox_visibility(auth, market)
        rows = conn.execute(
            f"SELECT * FROM master_alert_inbox WHERE {where} ORDER BY id DESC LIMIT ?", (*params, limit)
        ).fetchall()
        all_where, all_params = _inbox_visibility(auth, "all")
        unread_total, unread_by = _inbox_unread_counts(conn, all_where, all_params, actor)
        read_ids = set()
        if rows:
            ids = [r["id"] for r in rows]
            qmarks = ",".join("?" for _ in ids)
            for rr in conn.execute(
                f"SELECT alert_id FROM alert_reads WHERE actor = ? AND alert_id IN ({qmarks})", (actor, *ids)
            ).fetchall():
                read_ids.add(rr["alert_id"])
    finally:
        conn.close()
    mask_targets = []
    if role == "customer" and not auth.get("vip"):
        mask_targets = _inbox_mask_targets_for_customer(rows)
    items = []
    for r in rows:
        title = r["title"]
        body = r["body"]
        if mask_targets:
            title = _mask_inbox_text(title, mask_targets)
            body = _mask_inbox_text(body, mask_targets)
        items.append({
            "id": r["id"], "market": r["market"], "title": title, "body": body,
            "url": r["url"] or "/", "tag": r["tag"] or "",
            "isRead": (r["id"] in read_ids), "createdAt": r["created_at"],
        })
    return jsonify(ok=True, unreadCount=unread_total, unreadByMarket=unread_by, items=items)


@app.post("/api/inbox/alerts/read")
def inbox_alerts_read():
    """직원·고객용 사서함 읽음 처리 (actor 별 alert_reads 기록 — 마스터 is_read와 분리)."""
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    if role == "master":
        return jsonify(ok=False, error="마스터는 마스터 알림함 API를 사용해 주세요."), 400
    data = request.get_json(silent=True) or {}
    read_all = bool(data.get("all"))
    read_market = str(data.get("market") or "").strip().lower()
    if read_all:
        if read_market and read_market not in ("all", "kr", "coin", "futures", "system"):
            return jsonify(ok=False, error="market은 all, kr, coin, futures 중 하나여야 합니다."), 400
    elif data.get("id") is None:
        return jsonify(ok=False, error="id 또는 all:true 가 필요합니다."), 400
    else:
        try:
            alert_id = int(data.get("id"))
        except Exception:
            return jsonify(ok=False, error="id가 올바르지 않습니다."), 400
    actor = _inbox_actor_key(auth)
    now_iso = datetime.now(KST).isoformat(timespec="seconds")
    conn = get_db()
    try:
        if read_all:
            where, params = _inbox_visibility(auth, read_market if (read_market and read_market != "all") else "all")
            ids = [r["id"] for r in conn.execute(
                f"SELECT id FROM master_alert_inbox WHERE {where} AND NOT EXISTS "
                "(SELECT 1 FROM alert_reads r WHERE r.actor = ? AND r.alert_id = master_alert_inbox.id)",
                (*params, actor),
            ).fetchall()]
            for i in ids:
                conn.execute(
                    "INSERT OR IGNORE INTO alert_reads (actor, alert_id, read_at) VALUES (?, ?, ?)",
                    (actor, i, now_iso),
                )
        else:
            where, params = _inbox_visibility(auth, "all")
            row = conn.execute(
                f"SELECT id FROM master_alert_inbox WHERE id = ? AND {where}", (alert_id, *params)
            ).fetchone()
            if not row:
                return jsonify(ok=False, error="해당 알림을 찾을 수 없습니다."), 404
            conn.execute(
                "INSERT OR IGNORE INTO alert_reads (actor, alert_id, read_at) VALUES (?, ?, ?)",
                (actor, alert_id, now_iso),
            )
        conn.commit()
        all_where, all_params = _inbox_visibility(auth, "all")
        unread_total, by = _inbox_unread_counts(conn, all_where, all_params, actor)
    finally:
        conn.close()
    return jsonify(ok=True, unreadCount=unread_total, unreadByMarket=by)


def _customer_report_level_id(auth):
    """고객 진단 일일 한도 등급: VIP(100랏+ 또는 vip_until 유효) Lv.3 3회 / 거래회원(curLots>0) Lv.2 2회 / 회원 Lv.1 1회."""
    cur = float(auth.get("curLots") or 0.0)
    if auth.get("vip") or cur >= 100.0:
        return "Lv.3"
    if cur > 0:
        return "Lv.2"
    return "Lv.1"


@app.get("/api/diag/reports")
def role_diag_reports():
    """직원·고객용 역할별 종목진단 내역 조회.
    - 고객: owner_uid == 본인 uid 요청만 (다른 고객 요청·관리 필드 절대 비노출)
    - 직원: owner_staff == 본인 staffId 요청만 (다른 팀 고객 리드 비노출)
    """
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    if role == "master":
        return jsonify(ok=False, error="마스터는 마스터 종목진단 API를 사용해 주세요."), 400
    date_kst = datetime.now(KST).strftime("%Y-%m-%d")
    is_customer = role == "customer"
    conn = _report_conn()
    try:
        if is_customer:
            uid = auth["uid"]
            level_id = _customer_report_level_id(auth)
            limit = int(RADAR_QUEST_BY_ID[level_id]["reportLimit"])
            rows = conn.execute(
                "SELECT * FROM stock_reports WHERE owner_uid = ? ORDER BY id DESC LIMIT 30", (uid,)
            ).fetchall()
            today_count = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE date_kst = ? AND owner_uid = ?", (date_kst, uid)
            ).fetchone()[0]
            total = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE owner_uid = ?", (uid,)
            ).fetchone()[0]
        else:
            sid = auth["staffId"]
            level_id = _radar_level_id(request.args.get("simulatedLevel"), default="Lv.3")
            limit = int(RADAR_QUEST_BY_ID[level_id]["reportLimit"])
            rows = conn.execute(
                "SELECT * FROM stock_reports WHERE owner_staff = ? ORDER BY id DESC LIMIT 30", (sid,)
            ).fetchall()
            today_count = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE date_kst = ? AND owner_staff = ? AND COALESCE(owner_uid,'') = ''",
                (date_kst, sid),
            ).fetchone()[0]
            total = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE owner_staff = ?", (sid,)
            ).fetchone()[0]
    finally:
        conn.close()
    return jsonify(
        ok=True, items=[_report_row_dict(r) for r in rows], total=total, todayCount=today_count,
        dateKst=date_kst, level=level_id, limit=limit, remaining=max(0, limit - today_count),
        statuses=list(REPORT_STATUSES), disclaimer=REPORT_DISCLAIMER, message=REPORT_DONE_MSG,
    )


@app.post("/api/diag/report")
def role_diag_report_create():
    """직원·고객용 종목진단 요청 접수.
    - 고객: 일일 한도를 서버가 DB 랏수로 계산(클라이언트 simulatedLevel 무시) · owner_uid/owner_staff 기록
    - 직원: owner_staff = 본인 staffId (다른 팀 리드와 격리)
    """
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    role = auth.get("role")
    if role == "master":
        return jsonify(ok=False, error="마스터는 마스터 종목진단 API를 사용해 주세요."), 400
    data = request.get_json(silent=True) or {}
    market_raw = str(data.get("market") or "").strip().lower()
    if market_raw in ("kr", "국내주식", "주식", "stock"):
        market = "kr"
    elif market_raw in ("coin", "코인", "crypto"):
        market = "coin"
    else:
        return jsonify(ok=False, error="시장은 국내주식(kr) 또는 코인(coin) 중에서 선택해 주세요."), 400
    name = str(data.get("symbol_name") if data.get("symbol_name") is not None else (data.get("symbolName") or "")).strip()
    if not name:
        return jsonify(ok=False, error="종목명을 입력해 주세요."), 400
    if len(name) > 60:
        return jsonify(ok=False, error="종목명은 60자 이하로 입력해 주세요."), 400
    avg = _radar_num(data.get("avg_price") if data.get("avg_price") is not None else data.get("avgPrice"))
    qty = _radar_num(data.get("qty"))
    amount = _radar_num(data.get("amount"))
    if avg is None or avg <= 0:
        return jsonify(ok=False, error="매수가는 0보다 큰 숫자로 입력해 주세요."), 400
    if qty is None or qty <= 0:
        return jsonify(ok=False, error="수량은 0보다 큰 숫자로 입력해 주세요."), 400
    if amount is None or amount <= 0:
        amount = avg * qty
    avg = round(avg, 4)
    qty = round(qty, 4)
    amount = round(amount, 2)
    now = datetime.now(KST)
    date_kst = now.strftime("%Y-%m-%d")
    created_at = now.strftime("%Y-%m-%d %H:%M:%S KST")
    is_customer = role == "customer"
    if is_customer:
        uid = auth["uid"]
        level_id = _customer_report_level_id(auth)
        owner_uid = uid
        owner_staff = auth.get("ownerStaff") or ""
    else:
        uid = ""
        level_id = _radar_level_id(
            data.get("simulatedLevel") if data.get("simulatedLevel") is not None else data.get("level"),
            default="Lv.3",
        )
        owner_uid = ""
        owner_staff = auth["staffId"]
    limit = int(RADAR_QUEST_BY_ID[level_id]["reportLimit"])
    conn = _report_conn()
    try:
        if is_customer:
            used = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE date_kst = ? AND owner_uid = ?", (date_kst, uid)
            ).fetchone()[0]
        else:
            used = conn.execute(
                "SELECT COUNT(*) FROM stock_reports WHERE date_kst = ? AND owner_staff = ? AND COALESCE(owner_uid,'') = ''",
                (date_kst, owner_staff),
            ).fetchone()[0]
        if used >= limit:
            return jsonify(
                ok=False, code="daily_limit", level=level_id, limit=limit, used=used, remaining=0,
                error=f"오늘 방향성 브리핑 요청 한도({limit}건)를 모두 사용했습니다. " + _report_next_hint(level_id),
            ), 429
        cur3 = conn.execute(
            "INSERT INTO stock_reports (market, symbol_name, avg_price, qty, amount, status, expert_note, created_at_kst, date_kst, owner_uid, owner_staff) "
            "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (market, name, avg, qty, amount, REPORT_STATUSES[0], "", created_at, date_kst, owner_uid, owner_staff),
        )
        conn.commit()
        row = conn.execute("SELECT * FROM stock_reports WHERE id = ?", (cur3.lastrowid,)).fetchone()
        item = _report_row_dict(row)
        used_after = used + 1
    finally:
        conn.close()
    try:
        _master_telegram_notify_report(item)
    except Exception:
        pass
    return jsonify(
        ok=True, message=REPORT_DONE_MSG, item=item,
        level=level_id, limit=limit, used=used_after, remaining=max(0, limit - used_after),
        todayCount=used_after, dateKst=date_kst, disclaimer=REPORT_DISCLAIMER,
    )


# ---------------------------------------------------------------------------
# 고객 1:1 텔레그램 알림 연결 (@gsi_prodesk_alert_bot)
# - 봇 토큰/유저네임/웹훅 시크릿은 환경변수에서만 읽는다 (코드·응답·로그에 절대 노출 금지)
#   CUSTOMER_TG_BOT_TOKEN, CUSTOMER_TG_BOT_USERNAME(기본 gsi_prodesk_alert_bot),
#   CUSTOMER_TG_WEBHOOK_SECRET(없으면 토큰 SHA-256 앞 24자 파생)
# - 환경변수 미설정 시에도 503 없이 정상 deep-link 안내 + 웹훅은 로깅만 하고 200 (graceful degraded)
# ---------------------------------------------------------------------------
CUSTOMER_TG_DEFAULT_BOT_USERNAME = "gsi_prodesk_alert_bot"
CUSTOMER_TG_PAYLOAD_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")


def _customer_tg_token():
    return (os.environ.get("CUSTOMER_TG_BOT_TOKEN") or "").strip()


def _customer_tg_bot_username():
    u = (os.environ.get("CUSTOMER_TG_BOT_USERNAME") or CUSTOMER_TG_DEFAULT_BOT_USERNAME).strip().lstrip("@")
    return u or CUSTOMER_TG_DEFAULT_BOT_USERNAME


def _customer_tg_webhook_secret():
    s = (os.environ.get("CUSTOMER_TG_WEBHOOK_SECRET") or "").strip()
    if s:
        return s
    tok = _customer_tg_token()
    if not tok:
        return ""
    return hashlib.sha256(tok.encode("utf-8")).hexdigest()[:24]


def _customer_tg_payload_ok(code):
    return bool(CUSTOMER_TG_PAYLOAD_RE.match((code or "").strip()))


def _customer_tg_license_info(conn, uid):
    """uid 의 이용 상태·등급. (없으면 None)"""
    uid = (uid or "").strip()
    if not uid:
        return None
    if uid == "MASTER":
        return {"active": True, "expired": False, "locked": False, "vip": True, "grade": "VIP"}
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if not row:
        return None
    try:
        d = row_to_dict(row)
    except Exception:
        return {"active": False, "expired": True, "locked": False, "vip": False, "grade": "일반"}
    return {
        "active": bool(d.get("active")),
        "expired": bool(d.get("expired")),
        "locked": bool(d.get("locked")),
        "vip": bool(d.get("vip")),
        "grade": "VIP" if d.get("vip") else "일반",
    }


def _customer_tg_issue_start_code(uid, conn=None):
    """uid → Telegram /start payload([A-Za-z0-9_-]{1,64}) 코드를 발급/재사용."""
    own = conn is None
    if own:
        conn = get_db()
    try:
        row = conn.execute(
            "SELECT code FROM customer_tg_start_codes WHERE uid = ? ORDER BY created_at DESC LIMIT 1", (uid,)
        ).fetchone()
        if row is not None and _customer_tg_payload_ok(row["code"]):
            return row["code"]
        for _ in range(8):
            code = secrets.token_urlsafe(16)  # 22자 · [A-Za-z0-9_-]만 사용
            if conn.execute("SELECT 1 FROM customer_tg_start_codes WHERE code = ?", (code,)).fetchone():
                continue
            conn.execute(
                "INSERT INTO customer_tg_start_codes (code, uid, created_at) VALUES (?, ?, ?)",
                (code, uid, datetime.now(KST).isoformat()),
            )
            conn.commit()
            return code
        raise RuntimeError("failed to issue customer tg start code")
    finally:
        if own:
            conn.close()


def _customer_tg_resolve_start(payload, conn):
    """Telegram /start payload → 고객 uid (등록된 코드 + 존재하는 licenses.uid 검증)."""
    code = (payload or "").strip()
    if not _customer_tg_payload_ok(code):
        return None
    row = conn.execute("SELECT uid FROM customer_tg_start_codes WHERE code = ?", (code,)).fetchone()
    if row is None:
        return None
    uid = row["uid"]
    if uid == "MASTER":
        return uid
    if conn.execute("SELECT 1 FROM licenses WHERE uid = ?", (uid,)).fetchone() is None:
        return None
    return uid


def _customer_tg_send_message(chat_id, text):
    """고객 chat_id 로 텔레그램 메시지 발송. (ok, reason) · reason/로그에 토큰을 절대 싣지 않는다."""
    token = _customer_tg_token()
    if not token:
        app.logger.warning("customer telegram reply skipped: CUSTOMER_TG_BOT_TOKEN is not set")
        return False, "token_missing"
    try:
        resp = requests.post(
            f"https://api.telegram.org/bot{token}/sendMessage",
            json={"chat_id": str(chat_id), "text": text, "disable_web_page_preview": True},
            timeout=8,
        )
        try:
            body = resp.json()
        except Exception:
            body = {}
        if resp.status_code == 200 and body.get("ok"):
            return True, "sent"
        desc = str(body.get("description") or "").strip()[:120]
        return False, f"telegram api error ({resp.status_code})" + (f": {desc}" if desc else "")
    except Exception as e:
        # 예외 문자열에는 bot URL(토큰 포함)이 들어갈 수 있으므로 클래스 이름만 남긴다
        return False, f"telegram request failed ({type(e).__name__})"


def send_customer_telegram_alert(uid, text):
    """연결된 고객 1:1 텔레그램으로 알림 발송. (ok, reason)
    이용 만료·정지 고객은 발송하지 않는다(만료 차단), /stop 으로 끊은 고객도 발송하지 않는다."""
    uid = (uid or "").strip()
    if not uid:
        return False, "uid missing"
    conn = get_db()
    try:
        lic = _customer_tg_license_info(conn, uid)
        if lic is None:
            return False, "unknown uid"
        if not lic["active"]:
            return False, ("expired" if lic["expired"] else "locked")
        link = conn.execute("SELECT * FROM customer_telegram_links WHERE uid = ?", (uid,)).fetchone()
        if link is None:
            return False, "not linked"
        if link["active"] != 1:
            return False, "inactive"
        chat_id = link["chat_id"]
    finally:
        conn.close()
    return _customer_tg_send_message(chat_id, text)


@app.get("/api/customer/telegram/status")
def customer_telegram_status():
    uid = (request.args.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="uid가 필요합니다."), 400
    bot_username = _customer_tg_bot_username()
    conn = get_db()
    try:
        link = conn.execute("SELECT * FROM customer_telegram_links WHERE uid = ?", (uid,)).fetchone()
        lic = _customer_tg_license_info(conn, uid)
        if lic is None and link is None:
            return jsonify(
                ok=False, linked=False, active=False, botUsername=bot_username, startUrl="",
                error="등록되지 않은 고객 코드입니다.",
            ), 404
        code = _customer_tg_issue_start_code(uid, conn)
        linked = bool(link is not None and link["active"] == 1)
        out = {
            "ok": True,
            "uid": uid,
            "linked": linked,
            "active": bool(link is not None and link["active"] == 1),
            "botUsername": bot_username,
            "startUrl": f"https://t.me/{bot_username}?start={code}",
            "tgUsername": (link["tg_username"] or "") if link is not None else "",
            "linkedAt": (link["linked_at"] or "") if link is not None else "",
            "licenseActive": bool(lic and lic["active"]),
            "licenseExpired": bool(lic and lic["expired"]),
            "grade": (lic["grade"] if lic else ""),
            "configured": bool(_customer_tg_token()),
        }
    finally:
        conn.close()
    return jsonify(**out)


@app.post("/api/customer/telegram/unlink")
def customer_telegram_unlink():
    data = request.get_json(silent=True) or {}
    uid = str(data.get("uid") or request.args.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="uid가 필요합니다."), 400
    conn = get_db()
    try:
        row = conn.execute("SELECT * FROM customer_telegram_links WHERE uid = ?", (uid,)).fetchone()
        if row is None:
            return jsonify(ok=True, unlinked=False, linked=False)
        conn.execute("UPDATE customer_telegram_links SET active = 0 WHERE uid = ?", (uid,))
        conn.commit()
    finally:
        conn.close()
    return jsonify(ok=True, unlinked=True, linked=False)


@app.post("/api/telegram/customer/webhook")
def customer_telegram_webhook():
    provided = (request.args.get("secret") or "").strip()
    if not provided:
        provided = (request.headers.get("X-Telegram-Bot-Api-Secret-Token") or "").strip()
    expected = _customer_tg_webhook_secret()
    if not expected or not provided or not hmac.compare_digest(provided, expected):
        return jsonify(ok=False, error="unauthorized"), 403
    update = request.get_json(silent=True) or {}
    msg = update.get("message") or update.get("edited_message") or {}
    chat = msg.get("chat") or {}
    chat_id = str(chat.get("id") or "").strip()
    from_user = msg.get("from") or {}
    tg_username = str(from_user.get("username") or "").strip()
    text = str(msg.get("text") or "").strip()
    if not chat_id or not text:
        return jsonify(ok=True, ignored=True)
    parts = text.split()
    cmd = parts[0].split("@")[0].lower()
    now_iso = datetime.now(KST).isoformat()
    conn = get_db()
    try:
        reply = ""
        if cmd == "/start":
            payload = parts[1] if len(parts) > 1 else ""
            uid = _customer_tg_resolve_start(payload, conn)
            lic = _customer_tg_license_info(conn, uid) if uid else None
            if not uid or lic is None:
                reply = (
                    "⚠️ 연결 코드가 올바르지 않습니다.\n"
                    "GSI Pro-Desk 알림 설정에서 [✈️ 텔레그램 알림 받기] 버튼을 다시 눌러 주세요."
                )
            else:
                conn.execute(
                    "INSERT INTO customer_telegram_links (uid, chat_id, tg_username, linked_at, active) "
                    "VALUES (?, ?, ?, ?, 1) "
                    "ON CONFLICT(uid) DO UPDATE SET chat_id=excluded.chat_id, tg_username=excluded.tg_username, "
                    "linked_at=excluded.linked_at, active=1",
                    (uid, chat_id, tg_username, now_iso),
                )
                conn.commit()
                state_txt = "활성" if lic["active"] else "만료"
                reply = (
                    "✅ GSI 실시간 알림 연결 완료!\n"
                    f"현재 상태: {state_txt} · 알림 등급 자동 반영됩니다.\n"
                    "중단하려면 /stop 입력"
                )
                if not lic["active"]:
                    reply += "\n※ 현재 이용 기간이 만료되어 알림 발송은 중단된 상태입니다."
        elif cmd == "/stop":
            cur = conn.execute(
                "UPDATE customer_telegram_links SET active = 0 WHERE chat_id = ? AND active = 1", (chat_id,)
            )
            conn.commit()
            if cur.rowcount > 0:
                reply = (
                    "🔕 GSI 실시간 알림이 중단되었습니다.\n"
                    "다시 받으려면 GSI Pro-Desk 알림 설정에서 [✈️ 텔레그램 알림 받기]를 눌러 주세요."
                )
            else:
                reply = "이미 텔레그램 알림이 중단된 상태입니다."
        elif cmd == "/status":
            rows = conn.execute(
                "SELECT * FROM customer_telegram_links WHERE chat_id = ? ORDER BY linked_at DESC", (chat_id,)
            ).fetchall()
            if not rows:
                reply = (
                    "아직 연결된 텔레그램 알림이 없습니다.\n"
                    "GSI Pro-Desk 알림 설정에서 [✈️ 텔레그램 알림 받기]를 눌러 연결해 주세요."
                )
            else:
                lines = ["📊 GSI 텔레그램 알림 상태"]
                for r in rows:
                    lic = _customer_tg_license_info(conn, r["uid"]) or {
                        "active": False, "expired": True, "locked": False, "vip": False, "grade": "일반"
                    }
                    link_txt = "연결됨" if r["active"] == 1 else "중단됨"
                    use_txt = "활성" if lic["active"] else ("만료" if lic["expired"] else "정지")
                    lines.append(f"▪ 연결: {link_txt} · 이용 상태: {use_txt} · 알림 등급: {lic['grade']}")
                reply = "\n".join(lines)
        elif cmd.startswith("/"):
            reply = "사용 가능한 명령: /status (상태 확인) · /stop (알림 중단)"
    finally:
        conn.close()
    reply_ok = False
    reply_reason = "no_reply"
    if reply:
        if not _customer_tg_token():
            app.logger.warning("customer telegram webhook handled without reply: CUSTOMER_TG_BOT_TOKEN is not set (cmd=%s)", cmd)
            reply_reason = "token_missing"
        else:
            reply_ok, reply_reason = _customer_tg_send_message(chat_id, reply)
            if not reply_ok:
                app.logger.warning("customer telegram webhook reply failed: %s (cmd=%s)", reply_reason, cmd)
    return jsonify(ok=True, handled=True, replied=bool(reply_ok), replyReason=reply_reason)


# ===========================================================================
# MASTER-ONLY 이벤트(🎁): 오늘의 맞히기 · 행운의 룰렛 · 주간 미션 · 지급 관리(미리보기)
# - 전 화면·전 API 100% 마스터 전용: 모든 API 첫 줄에서 _radar_guard() (X-Master-Pin == MASTER_PIN)
#   -> 고객(X-Customer-Uid)·직원(X-Staff-Id/Pass)·미리보기 토큰 모두 401
# - 금액($)·랏수 숫자 없는 라벨만 사용 · 시연 데이터는 '시연 데이터 포함' · '시안 예시' 로 명시
# ===========================================================================
EVENT_ACTOR_MASTER = "MASTER"
EVENT_ASSETS = {
    "btc": {"key": "btc", "label": "비트코인"},
    "ndx100": {"key": "ndx100", "label": "나스닥100"},
}
EVENT_SLICES = [
    {"idx": 0, "key": "diag", "label": "종목 진단 +1회"},
    {"idx": 1, "key": "vip1d", "label": "VIP 1일 체험"},
    {"idx": 2, "key": "bonus", "label": "보너스 스핀"},
    {"idx": 3, "key": "special", "label": "특별 혜택"},
    {"idx": 4, "key": "small", "label": "소액 리워드"},
    {"idx": 5, "key": "streak", "label": "연승 부스터"},
]
# 마스터 테스트 미리보기용 시연 기준값(실투표에 합산 · 라벨 '시연 데이터 포함')
# 비트코인: 기준 상승 71 · 하락 27(98표 → 72%·28%) + 상승 1표 => 상승 73% · 하락 27%
EVENT_SAMPLE_BASELINE = {
    "btc": {"up": 71, "down": 27},
    "ndx100": {"up": 64, "down": 35},
}
EVENT_WEEKLY_TOP_SAMPLE = [
    {"rank": 1, "name": "김**", "streak": 5},
    {"rank": 2, "name": "박**", "streak": 4},
    {"rank": 3, "name": "이**", "streak": 3},
]
EVENT_ADMIN_SAMPLE_ROWS = [
    {"key": "sample:1", "uid": "g8f2c1a9", "name": "김**", "staff": "제주01",
     "kind": "오늘의 맞히기", "detail": "비트코인 ▲ 상승 · 나스닥100 ▼ 하락"},
    {"key": "sample:2", "uid": "g4d7e2b3", "name": "박**", "staff": "골드스탁04",
     "kind": "행운의 룰렛", "detail": "종목 진단 +1회"},
    {"key": "sample:3", "uid": "g1a9c6f0", "name": "이**", "staff": "제주03",
     "kind": "행운의 룰렛", "detail": "VIP 1일 체험"},
    {"key": "sample:4", "uid": "g5b8d3e7", "name": "최**", "staff": "제주02",
     "kind": "주간 미션", "detail": "출석 3일 달성"},
]


def _event_today_kst():
    return datetime.now(KST).strftime("%Y-%m-%d")


def _event_norm_day(day):
    day = (day or "").strip()
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", day):
        try:
            datetime.strptime(day, "%Y-%m-%d")
            return day
        except Exception:
            return _event_today_kst()
    return _event_today_kst()


def _event_ticket_balance(conn, actor):
    row = conn.execute(
        "SELECT COALESCE(SUM(delta), 0) AS b FROM event_tickets WHERE actor = ?", (actor,)
    ).fetchone()
    return int(row["b"] or 0)


def _event_streak_days(conn, actor, day):
    """연승 불꽃 🔥: 오늘(미참여면 어제)부터 거슬러 연속으로 예측에 참여한 KST 일수."""
    rows = conn.execute(
        "SELECT DISTINCT day_kst FROM event_predictions WHERE actor = ? ORDER BY day_kst DESC", (actor,)
    ).fetchall()
    days = set(r["day_kst"] for r in rows)
    if not days:
        return 0
    cur = datetime.strptime(day, "%Y-%m-%d").date()
    if day not in days:
        cur = cur - timedelta(days=1)
    n = 0
    while cur.isoformat() in days:
        n += 1
        cur = cur - timedelta(days=1)
    return n


def _event_week_bounds(day):
    d = datetime.strptime(day, "%Y-%m-%d").date()
    start = d - timedelta(days=d.weekday())
    end = start + timedelta(days=6)
    return start.isoformat(), end.isoformat()


def _event_sentiment(conn, asset, day):
    base = EVENT_SAMPLE_BASELINE.get(asset, {"up": 50, "down": 50})
    up = int(base["up"])
    down = int(base["down"])
    real_up = real_down = 0
    for r in conn.execute(
        "SELECT pick, COUNT(*) AS c FROM event_predictions WHERE day_kst = ? AND asset = ? GROUP BY pick",
        (day, asset),
    ).fetchall():
        if r["pick"] == "up":
            real_up = int(r["c"])
        elif r["pick"] == "down":
            real_down = int(r["c"])
    total = up + down + real_up + real_down
    up_pct = int(round((up + real_up) * 100.0 / total)) if total > 0 else 50
    up_pct = max(0, min(100, up_pct))
    return {
        "upPct": up_pct,
        "downPct": 100 - up_pct,
        "totalVotes": total,
        "realVotes": real_up + real_down,
        "sampleVotes": up + down,
        "sampleIncluded": True,
        "sampleLabel": "시연 데이터 포함",
    }


def _event_admin_rows(conn, actor, day):
    claims = {
        r["claim_key"]: bool(r["paid"])
        for r in conn.execute("SELECT claim_key, paid FROM event_claims").fetchall()
    }
    rows = []
    for r in conn.execute(
        "SELECT * FROM event_predictions WHERE actor = ? ORDER BY id DESC LIMIT 10", (actor,)
    ).fetchall():
        a = EVENT_ASSETS.get(r["asset"], {"label": r["asset"]})
        key = "pred:%d" % r["id"]
        rows.append({
            "key": key,
            "uid": "MASTER(테스트)",
            "name": "캡틴",
            "staff": "마스터",
            "kind": "오늘의 맞히기",
            "detail": "%s · %s · %s" % (a["label"], "▲ 상승" if r["pick"] == "up" else "▼ 하락", r["day_kst"]),
            "paid": claims.get(key, False),
            "sample": False,
        })
    for r in conn.execute(
        "SELECT * FROM event_spins WHERE actor = ? ORDER BY id DESC LIMIT 10", (actor,)
    ).fetchall():
        key = "spin:%d" % r["id"]
        rows.append({
            "key": key,
            "uid": "MASTER(테스트)",
            "name": "캡틴",
            "staff": "마스터",
            "kind": "행운의 룰렛",
            "detail": "%s · %s" % (r["prize"], r["day_kst"]),
            "paid": claims.get(key, False),
            "sample": False,
        })
    for s in EVENT_ADMIN_SAMPLE_ROWS:
        rows.append({
            "key": s["key"],
            "uid": s["uid"],
            "name": s["name"],
            "staff": s["staff"],
            "kind": s["kind"],
            "detail": s["detail"],
            "paid": claims.get(s["key"], False),
            "sample": True,
        })
    return rows


def _event_state(conn, actor, day):
    day = _event_norm_day(day)
    predictions = {k: None for k in EVENT_ASSETS}
    for r in conn.execute(
        "SELECT asset, pick FROM event_predictions WHERE actor = ? AND day_kst = ?", (actor, day)
    ).fetchall():
        if r["asset"] in predictions:
            predictions[r["asset"]] = r["pick"]
    voted_today = any(v is not None for v in predictions.values())
    streak = _event_streak_days(conn, actor, day)
    tsum = conn.execute(
        "SELECT COALESCE(SUM(CASE WHEN delta > 0 THEN delta ELSE 0 END), 0) AS earned, "
        "COALESCE(SUM(CASE WHEN delta < 0 THEN -delta ELSE 0 END), 0) AS spent "
        "FROM event_tickets WHERE actor = ?",
        (actor,),
    ).fetchone()
    test_tickets = conn.execute(
        "SELECT COUNT(*) AS c FROM event_tickets WHERE actor = ? AND reason = 'master_test'", (actor,)
    ).fetchone()["c"] or 0
    week_start, week_end = _event_week_bounds(day)
    attend_days = conn.execute(
        "SELECT COUNT(DISTINCT day_kst) AS c FROM event_predictions WHERE actor = ? AND day_kst >= ? AND day_kst <= ?",
        (actor, week_start, week_end),
    ).fetchone()["c"] or 0
    diag_week = 0
    try:
        conn.execute(REPORT_TABLE_SQL)
        diag_week = conn.execute(
            "SELECT COUNT(*) AS c FROM stock_reports WHERE date_kst >= ? AND date_kst <= ?",
            (week_start, week_end),
        ).fetchone()["c"] or 0
    except Exception:
        diag_week = 0
    steps = [
        {"idx": 1, "label": "오늘 예측 참여", "done": bool(voted_today),
         "hint": "오늘의 맞히기 참여 완료" if voted_today else "비트코인 · 나스닥100 중 선택"},
        {"idx": 2, "label": "출석 3일", "done": int(attend_days) >= 3,
         "hint": "%d/3일" % min(int(attend_days), 3)},
        {"idx": 3, "label": "종목 진단 1회", "done": int(diag_week) >= 1,
         "hint": "이번 주 %d회" % int(diag_week) if int(diag_week) >= 1 else "📊 종목진단 1회 이용"},
    ]
    done_count = sum(1 for s in steps if s["done"])
    spins = []
    for r in conn.execute(
        "SELECT id, day_kst, spin_at, slice_idx, prize FROM event_spins WHERE actor = ? ORDER BY id DESC LIMIT 6",
        (actor,),
    ).fetchall():
        spins.append({
            "id": r["id"], "dayKst": r["day_kst"], "spinAt": r["spin_at"],
            "sliceIdx": int(r["slice_idx"]), "prize": r["prize"],
        })
    return {
        "dayKst": day,
        "actor": actor,
        "assets": [EVENT_ASSETS[k] for k in EVENT_ASSETS],
        "predictions": predictions,
        "votedToday": bool(voted_today),
        "sentiment": {k: _event_sentiment(conn, k, day) for k in EVENT_ASSETS},
        "streak": int(streak),
        "weeklyTop": EVENT_WEEKLY_TOP_SAMPLE,
        "weeklyTopLabel": "시안 예시",
        "tickets": {
            "balance": _event_ticket_balance(conn, actor),
            "earned": int(tsum["earned"] or 0),
            "spent": int(tsum["spent"] or 0),
            "testTickets": int(test_tickets),
        },
        "spins": spins,
        "slices": EVENT_SLICES,
        "mission": {"steps": steps, "doneCount": done_count, "progressPct": int(round(done_count * 100.0 / 3))},
        "sampleLabel": "시연 데이터 포함",
    }


@app.get("/api/master/event/state")
def api_master_event_state():
    g = _radar_guard()
    if g is not None:
        return g
    day = _event_norm_day(request.args.get("day"))
    actor = EVENT_ACTOR_MASTER
    conn = get_db()
    try:
        data = _event_state(conn, actor, day)
        data["adminRows"] = _event_admin_rows(conn, actor, day)
    finally:
        conn.close()
    return jsonify(ok=True, **data)


@app.post("/api/master/event/predict")
def api_master_event_predict():
    g = _radar_guard()
    if g is not None:
        return g
    body = request.get_json(silent=True) or {}
    asset = str(body.get("asset") or "").strip().lower()
    pick = str(body.get("pick") or "").strip().lower()
    if asset not in EVENT_ASSETS:
        return jsonify(ok=False, error="지원하지 않는 종목입니다."), 400
    if pick not in ("up", "down"):
        return jsonify(ok=False, error="상승 또는 하락을 선택해 주세요."), 400
    actor = EVENT_ACTOR_MASTER
    day = _event_today_kst()
    now_iso = datetime.now(KST).isoformat(timespec="seconds")
    conn = get_db()
    try:
        dup = conn.execute(
            "SELECT id FROM event_predictions WHERE actor = ? AND day_kst = ? AND asset = ?",
            (actor, day, asset),
        ).fetchone()
        if dup:
            data = _event_state(conn, actor, day)
            data["adminRows"] = _event_admin_rows(conn, actor, day)
            return jsonify(ok=False, duplicate=True, error="이미 오늘 예측에 참여했습니다. 하루 1회만 참여할 수 있습니다.", **data), 409
        had_any_today = conn.execute(
            "SELECT COUNT(*) AS c FROM event_predictions WHERE actor = ? AND day_kst = ?", (actor, day)
        ).fetchone()["c"] > 0
        conn.execute(
            "INSERT INTO event_predictions (actor, day_kst, asset, pick, created_at) VALUES (?, ?, ?, ?, ?)",
            (actor, day, asset, pick, now_iso),
        )
        ticket_granted = False
        if not had_any_today:
            conn.execute(
                "INSERT INTO event_tickets (actor, day_kst, delta, reason, created_at) VALUES (?, ?, 1, 'daily_prediction', ?)",
                (actor, day, now_iso),
            )
            ticket_granted = True
        conn.commit()
        data = _event_state(conn, actor, day)
        data["adminRows"] = _event_admin_rows(conn, actor, day)
    finally:
        conn.close()
    return jsonify(ok=True, asset=asset, pick=pick, ticketGranted=ticket_granted, **data)


@app.post("/api/master/event/test-ticket")
def api_master_event_test_ticket():
    g = _radar_guard()
    if g is not None:
        return g
    actor = EVENT_ACTOR_MASTER
    day = _event_today_kst()
    now_iso = datetime.now(KST).isoformat(timespec="seconds")
    conn = get_db()
    try:
        conn.execute(
            "INSERT INTO event_tickets (actor, day_kst, delta, reason, created_at) VALUES (?, ?, 1, 'master_test', ?)",
            (actor, day, now_iso),
        )
        conn.commit()
        data = _event_state(conn, actor, day)
        data["adminRows"] = _event_admin_rows(conn, actor, day)
    finally:
        conn.close()
    return jsonify(ok=True, testTicketAdded=1, **data)


@app.post("/api/master/event/spin")
def api_master_event_spin():
    g = _radar_guard()
    if g is not None:
        return g
    actor = EVENT_ACTOR_MASTER
    day = _event_today_kst()
    now_iso = datetime.now(KST).isoformat(timespec="seconds")
    conn = get_db()
    try:
        if _event_ticket_balance(conn, actor) <= 0:
            data = _event_state(conn, actor, day)
            data["adminRows"] = _event_admin_rows(conn, actor, day)
            return jsonify(ok=False, error="보유 티켓이 없습니다. 오늘 예측에 참여하거나 테스트 티켓을 받아 주세요.", **data), 400
        slice_idx = secrets.randbelow(len(EVENT_SLICES))
        slice_def = EVENT_SLICES[slice_idx]
        conn.execute(
            "INSERT INTO event_tickets (actor, day_kst, delta, reason, created_at) VALUES (?, ?, -1, 'spin', ?)",
            (actor, day, now_iso),
        )
        cur = conn.execute(
            "INSERT INTO event_spins (actor, day_kst, spin_at, slice_idx, prize) VALUES (?, ?, ?, ?, ?)",
            (actor, day, now_iso, slice_idx, slice_def["label"]),
        )
        spin_id = cur.lastrowid
        bonus_spin = False
        if slice_def["key"] == "bonus":
            conn.execute(
                "INSERT INTO event_tickets (actor, day_kst, delta, reason, created_at) VALUES (?, ?, 1, 'bonus_spin', ?)",
                (actor, day, now_iso),
            )
            bonus_spin = True
        conn.commit()
        data = _event_state(conn, actor, day)
        data["adminRows"] = _event_admin_rows(conn, actor, day)
    finally:
        conn.close()
    return jsonify(
        ok=True, spinId=spin_id, sliceIdx=slice_idx, prize=slice_def["label"],
        sliceKey=slice_def["key"], bonusSpin=bonus_spin, **data,
    )


@app.post("/api/master/event/claim-toggle")
def api_master_event_claim_toggle():
    g = _radar_guard()
    if g is not None:
        return g
    body = request.get_json(silent=True) or {}
    key = str(body.get("key") or "").strip()[:120]
    if not key:
        return jsonify(ok=False, error="key가 필요합니다."), 400
    paid = 1 if body.get("paid") else 0
    now_iso = datetime.now(KST).isoformat(timespec="seconds")
    conn = get_db()
    try:
        conn.execute(
            "INSERT OR REPLACE INTO event_claims (claim_key, paid, updated_at) VALUES (?, ?, ?)",
            (key, paid, now_iso),
        )
        conn.commit()
    finally:
        conn.close()
    return jsonify(ok=True, key=key, paid=bool(paid))


# ===========================================================================
# 2027 신규 4종 이벤트 포스터 연동 + '이벤트 바로가기' 참여 신청 (2026-12-28 전 회원 오픈)
# - 인증: _radar_read_guard() — 마스터(X-Master-Pin) · 직원 · 활성 고객(X-Customer-Uid) 모두 허용 · 무인증 401
# - HTML: 이벤트 모달은 전 회원 응답에 포함(?uid=), 마스터 전용 탭·패널은 ?uid= 응답에서만 제거 · ?preview= 는 통째 제거
# - 신청은 SQLite(event_applications)에 저장(중복 방지 UNIQUE) · 고객 신청 시 담당 팀장 텔레그램으로 실시간 알림
# - 담당자 매핑 없음/발송 실패여도 DB 저장·고객 응답 200 은 절대 실패하지 않고 notified 플래그만 남긴다
# - 문구에는 금지어 미사용(검증 스크립트 참고) · 금액·기간은 포스터 그대로
# ===========================================================================
EVENTS_2027 = [
    {
        "key": "newyear_2027_mission",
        "no": "01",
        "tag": "시즌 이벤트 · 1225 후속",
        "title": "신년 숫자 미션 2027",
        "summary": "수익금 숫자 2027에 도전하고 크레딧 받기",
        "period": "2027.1.1(금) ~ 1.10(일)",
        "image": "/static_events/ev01_newyear_2027.webp",
        "rules": [
            "기간 내 신규 입금 $500 이상 (또는 잔고 $500 이상 유지)",
            "0.5계약 이상 직접 청산 (TP/SL 자동청산 제외)",
        ],
        "rewards": [
            "1구간 수익금 +$20.27 → $100 크레딧",
            "2구간 수익금 +$202.70 → $300 크레딧",
            "3구간 수익금 +$2,027.00 → $1,000 크레딧",
        ],
        "notes": [
            "캡처 인증 · 각 구간 1인 1회",
            "크레딧 자체는 출금 불가(수익금 출금 가능) · 1인 1계좌 · 양방/초단타(3분 미만) 제외",
        ],
    },
    {
        "key": "newyear_first_sl_coupon",
        "no": "02",
        "tag": "시즌 이벤트",
        "title": "새해 첫 손절 50% 복구 쿠폰",
        "summary": "새해 첫 거래, 손실 부담을 절반으로",
        "period": "2026.12.28(월) ~ 2027.1.3(일)",
        "image": "/static_events/ev02_first_sl_coupon.webp",
        "rules": [
            "기간 내 신규 입금 $1,000 이상",
            "입금 후 첫 1건 거래 · 0.5계약 이상 · 3분 이상 보유",
        ],
        "rewards": [
            "첫 거래 손절 마감 시 손실액 50% 복구",
            "최대 $500 크레딧 · 1인 1회",
        ],
        "notes": [
            "크레딧 자체는 출금 불가(수익금 출금 가능) · 1인 1계좌 · 양방/초단타(3분 미만) 제외",
        ],
    },
    {
        "key": "winloss_breaker",
        "no": "03",
        "tag": "상시 이벤트",
        "title": "연승·연패 브레이커",
        "summary": "연속 수익도, 연속 손절도 멈춰 주는 상시 혜택",
        "period": "상시 운영 · 주 1회 지급",
        "image": "/static_events/ev03_winloss_breaker.webp",
        "rules": [
            "잔고 $1,000 이상 · 동일 계좌",
            "0.5계약 이상 · 3분 이상 보유",
        ],
        "rewards": [
            "연속 수익 3연승 → $100 크레딧",
            "연속 수익 5연승 → $300 크레딧",
            "연속 손절 5연패 위로 → $100 크레딧",
        ],
        "notes": [
            "판정: 수수료 포함 순수익 $1 이상 = 승 / 순손실 -$1 이하 = 패 · 본절 청산은 리셋 제외",
            "주 1회 · 높은 구간 우선 · 중복 불가",
            "크레딧 자체는 출금 불가(수익금 출금 가능) · 1인 1계좌 · 양방/초단타(3분 미만) 제외",
        ],
    },
    {
        "key": "weekly_attendance",
        "no": "04",
        "tag": "상시 이벤트 · 월~금 집계",
        "title": "주간 매매 개근 챌린지",
        "summary": "매일 1건씩, 매매 습관 만들고 크레딧 받기",
        "period": "상시 운영 · 주간 단위 집계",
        "image": "/static_events/ev04_weekly_attendance.webp",
        "rules": [
            "잔고 $500 이상",
            "매일 0.5계약 이상 · 3분 이상 보유 1건 이상",
        ],
        "rewards": [
            "주 3일 출석 → $70 크레딧",
            "주 5일 개근 → $200 크레딧",
        ],
        "notes": [
            "매주 주말 일괄 지급",
            "빨간날(휴장일)은 모수에서 자동 제외 · 예: 4영업일 주는 4일 개근 인정",
            "크레딧 자체는 출금 불가(수익금 출금 가능) · 1인 1계좌 · 양방/초단타(3분 미만) 제외",
        ],
    },
]
EVENTS_2027_BY_KEY = {e["key"]: e for e in EVENTS_2027}

# 담당 팀장(배정 직원) 텔레그램 chat_id 매핑 — 2026-12-17 @santa0079_bot 등록
# (work/telegram/staff_chats.json · 현직 영업자 7명). 환경변수 GSI_STAFF_TG_CHATS_JSON 으로 보강/변경 가능.
EVENTS_STAFF_TG_CHATS = {
    "제주02": {"chatId": "1962002348", "label": "제주02 재현"},
    "제주04": {"chatId": "5176340882", "label": "제주04 대훈"},
    "제주07": {"chatId": "8994883260", "label": "제주07 성욱"},
    "골드스탁04": {"chatId": "6593650787", "label": "골드스탁04 영섭"},
    "골드스탁07": {"chatId": "6534573356", "label": "골드스탁07 이슬"},
    "골드스탁08": {"chatId": "8946490037", "label": "골드스탁08 용훈"},
    "골드스탁10": {"chatId": "8624022862", "label": "골드스탁10 현성"},
}


def _events_staff_chat(staff_id):
    """담당 직원 ID → 텔레그램 {chatId, label}. 매핑이 없으면 None."""
    sid = re.sub(r"\s+", "", str(staff_id or "").strip())
    if not sid:
        return None
    table = {k: dict(v) for k, v in EVENTS_STAFF_TG_CHATS.items()}
    raw_env = (os.environ.get("GSI_STAFF_TG_CHATS_JSON") or "").strip()
    if raw_env:
        try:
            extra = json.loads(raw_env)
            if isinstance(extra, dict):
                for k, v in extra.items():
                    key = re.sub(r"\s+", "", str(k))
                    if isinstance(v, dict):
                        table[key] = {
                            "chatId": str(v.get("chatId") or v.get("chat_id") or "").strip(),
                            "label": str(v.get("label") or k),
                        }
                    else:
                        table[key] = {"chatId": str(v).strip(), "label": str(k)}
        except Exception:
            pass

    def _pick(key):
        ent = table.get(key)
        if ent and str(ent.get("chatId") or "").strip():
            return ent
        return None

    hit = _pick(sid)
    if hit:
        return hit
    # 짧은 표기 허용: 골드04 → 골드스탁04
    m = re.fullmatch(r"골드(?:스탁)?(\d{1,2})", sid)
    if m:
        hit = _pick("골드스탁" + m.group(1).zfill(2))
        if hit:
            return hit
    return None


def _events_telegram_send(chat_id, text):
    """지정한 chat_id(담당 팀장 개인 DM)로 텔레그램 알림 발송. (ok, reason) · 토큰/예외 문자열은 밖으로 내보내지 않는다."""
    token = (os.environ.get("TELEGRAM_BOT_TOKEN") or os.environ.get("GSI_TELEGRAM_BOT_TOKEN") or "").strip()
    if not token:
        app.logger.warning("events telegram skipped: TELEGRAM_BOT_TOKEN is not set")
        return False, "token_missing"
    try:
        resp = requests.post(
            f"https://api.telegram.org/bot{token}/sendMessage",
            json={"chat_id": str(chat_id), "text": text, "disable_web_page_preview": True},
            timeout=8,
        )
        try:
            body = resp.json()
        except Exception:
            body = {}
        if resp.status_code == 200 and body.get("ok"):
            return True, "sent"
        desc = str(body.get("description") or "").strip()[:120]
        return False, f"telegram api error ({resp.status_code})" + (f": {desc}" if desc else "")
    except Exception as e:
        return False, f"telegram request failed ({type(e).__name__})"


def _events_apply_notify_text(actor, ev, now_kst):
    name = str(actor.get("memberName") or "").strip()
    uid = str(actor.get("uid") or actor.get("memberId") or "").strip()
    # 성함이 비어 있는 구형 고객은 uid 를 이름으로 쓰고, 이름==uid 면 중복 표기하지 않는다
    who = f"{name}({uid})" if (name and uid and name != uid) else (name or uid or "회원")
    when = now_kst.strftime("%Y-%m-%d %H:%M")
    return (
        f"🎁 [이벤트 신청] {who}님이 '{ev.get('title')}'에 참여 신청했습니다!\n"
        f"· 시각: {when} KST\n"
        f"· 진행: {ev.get('period') or '-'}"
    )


def _events_notify_owner_staff(actor, ev, now_kst):
    """고객 신청 → 배정된 담당 팀장 텔레그램 알림. 실패해도 절대 예외를 던지지 않는다.
    반환: (notified: bool, reason: str, chat_id: str, owner_staff: str)"""
    owner = str(actor.get("ownerStaff") or "").strip()
    try:
        chat = _events_staff_chat(owner)
        if not chat:
            return False, ("staff_chat_unmapped" if owner else "owner_staff_missing"), "", owner
        ok, reason = _events_telegram_send(chat["chatId"], _events_apply_notify_text(actor, ev, now_kst))
        return bool(ok), str(reason or ""), str(chat["chatId"]), owner
    except Exception as e:
        try:
            app.logger.warning("events notify failed: %s", type(e).__name__)
        except Exception:
            pass
        return False, "notify_exception", "", owner


def _events_actor_from_auth(auth):
    """_radar_read_guard 인증 결과 → 이벤트 신청 주체(마스터·직원·고객)."""
    role = str((auth or {}).get("role") or "")
    if role == "master":
        return {
            "memberId": EVENT_ACTOR_MASTER, "memberName": "캡틴", "role": "master",
            "isMaster": True, "isCustomer": False, "staffId": "", "uid": "", "ownerStaff": "",
        }
    if role == "customer":
        uid = str(auth.get("uid") or "").strip()
        # 성함(display_name)이 비어 있는 구형 고객은 uid 를 표시 이름으로 쓴다
        name = str(auth.get("displayName") or "").strip() or uid or "회원"
        return {
            "memberId": uid, "memberName": name, "role": "customer",
            "isMaster": False, "isCustomer": True, "staffId": "", "uid": uid,
            "ownerStaff": str(auth.get("ownerStaff") or "").strip(),
        }
    sid = str(auth.get("staffId") or "").strip()
    return {
        "memberId": "STAFF:" + sid, "memberName": str(auth.get("staffName") or sid or "직원"),
        "role": "staff", "isMaster": False, "isCustomer": False, "staffId": sid,
        "uid": "", "ownerStaff": "",
    }


def _event_application_dict(r):
    keys = r.keys()
    return {
        "id": r["id"], "memberId": r["member_id"], "memberName": r["member_name"],
        "eventKey": r["event_key"], "eventTitle": r["event_title"],
        "createdAt": r["created_at"], "status": r["status"],
        "ownerStaff": r["owner_staff"] if "owner_staff" in keys else "",
        "notified": bool(r["notified"]) if "notified" in keys else False,
        "notifiedTo": r["notified_to"] if "notified_to" in keys else "",
        "notifyReason": r["notify_reason"] if "notify_reason" in keys else "",
        "notifiedAt": r["notified_at"] if "notified_at" in keys else "",
    }


def _event_application_rows(conn, member_id):
    rows = conn.execute(
        "SELECT id, member_id, member_name, event_key, event_title, created_at, status, "
        "owner_staff, notified, notified_to, notify_reason, notified_at "
        "FROM event_applications WHERE member_id = ? ORDER BY id DESC",
        (member_id,),
    ).fetchall()
    return [_event_application_dict(r) for r in rows]


def _event_application_rows_all(conn, limit=300):
    """마스터 신청 내역 목록: 전체 회원의 4종 이벤트 신청(최신순)."""
    rows = conn.execute(
        "SELECT id, member_id, member_name, event_key, event_title, created_at, status, "
        "owner_staff, notified, notified_to, notify_reason, notified_at "
        "FROM event_applications ORDER BY id DESC LIMIT ?",
        (int(limit),),
    ).fetchall()
    return [_event_application_dict(r) for r in rows]


def _event_applied_map(rows):
    return {
        r["eventKey"]: {"status": r["status"], "createdAt": r["createdAt"]}
        for r in rows
    }


def _events_state_payload(conn, actor):
    rows = _event_application_rows(conn, actor["memberId"])
    payload = {
        "events": EVENTS_2027,
        "applied": _event_applied_map(rows),
        "rows": rows,
        "actor": {
            "memberId": actor["memberId"], "memberName": actor["memberName"],
            "role": actor["role"], "ownerStaff": actor.get("ownerStaff") or "",
        },
    }
    if actor.get("isMaster"):
        all_rows = _event_application_rows_all(conn)
        counts = {}
        for r in all_rows:
            counts[r["eventKey"]] = counts.get(r["eventKey"], 0) + 1
        payload["allRows"] = all_rows
        payload["counts"] = counts
        payload["totalCount"] = len(all_rows)
    return payload


@app.get("/api/events/state")
def api_events_state():
    # 전 회원 공개: 마스터(X-Master-Pin) · 직원 · 활성 고객(X-Customer-Uid) 허용(_radar_read_guard)
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    actor = _events_actor_from_auth(auth)
    conn = get_db()
    try:
        payload = _events_state_payload(conn, actor)
    finally:
        conn.close()
    return jsonify(ok=True, testMode=bool(actor["isMaster"]), **payload)


@app.post("/api/events/apply")
def api_events_apply():
    # 전 회원 공개: 마스터 · 직원 · 활성 고객 모두 신청 가능(_radar_read_guard)
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    actor = _events_actor_from_auth(auth)
    body = request.get_json(silent=True) or {}
    event_key = str(body.get("event_key") or "").strip()
    ev = EVENTS_2027_BY_KEY.get(event_key)
    if not ev:
        return jsonify(ok=False, error="없는 이벤트입니다."), 400
    if body.get("agree") is not True:
        return jsonify(ok=False, error="참여 조건 확인에 동의해 주세요."), 400
    member_id = actor["memberId"]
    member_name = actor["memberName"]
    now_kst = datetime.now(KST)
    now_iso = now_kst.isoformat(timespec="seconds")
    conn = get_db()
    try:
        dup = conn.execute(
            "SELECT id, status, created_at FROM event_applications WHERE member_id = ? AND event_key = ?",
            (member_id, event_key),
        ).fetchone()
        if dup:
            payload = _events_state_payload(conn, actor)
            return jsonify(
                ok=False, duplicate=True, error="이미 신청한 이벤트입니다.",
                eventKey=event_key, eventTitle=ev["title"], testMode=bool(actor["isMaster"]), **payload,
            ), 409
        cur = conn.execute(
            "INSERT INTO event_applications (member_id, member_name, event_key, event_title, created_at, status, owner_staff) "
            "VALUES (?, ?, ?, ?, ?, ?, ?)",
            (member_id, member_name, event_key, ev["title"], now_iso, "신청완료", actor.get("ownerStaff") or ""),
        )
        app_id = cur.lastrowid
        conn.commit()
    finally:
        conn.close()

    # 담당 팀장 텔레그램 알림: 실제 고객 신청만 발송(마스터·직원 테스트 신청 제외) · 실패해도 저장/200 유지
    notified = False
    notify_reason = "master_test" if actor["isMaster"] else ("staff_test" if not actor["isCustomer"] else "")
    notify_chat = ""
    owner_staff = actor.get("ownerStaff") or ""
    if actor["isCustomer"]:
        notified, notify_reason, notify_chat, owner_staff = _events_notify_owner_staff(actor, ev, now_kst)
    try:
        conn = get_db()
        try:
            conn.execute(
                "UPDATE event_applications SET owner_staff = ?, notified = ?, notified_to = ?, "
                "notify_reason = ?, notified_at = ? WHERE id = ?",
                (
                    owner_staff, 1 if notified else 0, notify_chat if notified else "",
                    str(notify_reason or ""), now_iso if notified else "", app_id,
                ),
            )
            conn.commit()
        finally:
            conn.close()
    except Exception as e:
        try:
            app.logger.warning("events notify flag update failed: %s", type(e).__name__)
        except Exception:
            pass

    conn = get_db()
    try:
        payload = _events_state_payload(conn, actor)
    finally:
        conn.close()
    application = next((r for r in payload["rows"] if r["id"] == app_id), None)
    return jsonify(
        ok=True, testMode=bool(actor["isMaster"]), notified=bool(notified),
        notifyReason=str(notify_reason or ""), eventKey=event_key, eventTitle=ev["title"],
        application=application, **payload,
    )


# ===========================================================================
# 컬쳐캐피탈 VIP 분석카드 + VIP 브리핑 (2026-12-28, 2026-12-29 전 회원 오픈)
# - 마스터 전용 /api/master/vip-overseas 는 _radar_guard()(X-Master-Pin == MASTER_PIN) 그대로 유지(고객·직원·미리보기 401)
# - 전 회원 공개 /api/vip-cards · /api/vip-cards/scorecard 는 _radar_read_guard()(마스터·직원·활성 고객)
#   · 일반·거래회원(Lv.1·Lv.2) 응답에서는 2번 이하 카드의 이미지 URL·종목명·코드·가격·브리핑을 서버에서 전부 제거(locked:true)
#   · VIP(Lv.3, cur_lots>=100)·마스터·직원 응답에만 2장 전체 + 서명된 2번 카드 이미지 URL 제공
# - HTML 섹션·확대 모달은 index.html 의 VIP_OVERSEAS_* 마커로 감싸 ?preview= 응답에서 제거
VIP_CARDS_TITLE = "컬쳐캐피탈 VIP 분석카드"
# - 모든 수치는 work/overseas-view-kr-stocks/해외시각_국내주식_실측_샘플.md ·
#   handoffs/💎-vip-프리미엄-픽-샘플-시안-주식-2-코인-2/vip-premium-pick-sample.md 실측값만 사용
# - 코인 가격은 달러와 원화(1,332.8원/달러 기준)를 병기한다
# ===========================================================================
VIP_OVERSEAS_FX_KRW = 1349.25
VIP_OVERSEAS_AS_OF = "2026-12-30"
VIP_OVERSEAS_TABS = [
 {
  "key": "kr",
  "label": "🇰🇷 국내주식 (해외 시각)",
  "picks": [
   {
    "key": "samsungbio",
    "rank": 1,
    "name": "삼성바이오로직스",
    "ticker": "207940",
    "market": "KOSPI · 국내주식",
    "badgeText": "컬쳐캐피탈 × GSI · VIP 분석카드 · 2026.12.30 · 국내주식 ① 공개",
    "price": "1,530,000원",
    "priceKrw": "",
    "change": "+4.29%",
    "changeDir": "up",
    "asOf": "2026-12-30 10:09 기준",
    "tagline": "유럽 CMO 계약 2,738억 확정 — 파업 리스크 종지부 기대",
    "image": "/static_vip_cards/vip_card_samsungbio.webp",
    "imageAlt": "컬쳐캐피탈 VIP 분석카드 · 삼성바이오로직스",
    "reason": "유럽 CMO 계약 935억→2,738억 증액 공시 + 임단협 잠정합의 찬반투표 12/30 마감 — 창사 첫 파업 리스크 해소 기대",
    "intent": "12/29 공시로 유럽 제약사 CMO 계약이 935억원에서 2,738억원으로 확정됐고(2025년 연결매출의 6.01%·2031.12.31까지), 노사 임단협 잠정합의안(임금 평균 6.2% 인상) 조합원 찬반투표가 오늘(12/30) 마감된다. 코스피 -1.51%·반도체 약세 속 +4.29%로 바이오 강세를 이끌었다.",
    "why": [
     "12/29 공시 — 유럽 제약사 CMO 계약이 935억원에서 **2,738억원**으로 1,803억원 증액 (2025년 연결매출의 6.01% · 2031.12.31까지)",
     "노사 임단협 잠정합의(임금 평균 6.2%↑) — **오늘(12/30) 조합원 찬반투표 마감**. 가결 시 창사 첫 파업·부분파업 리스크 해소",
     "오늘 코스피 **-1.51%**·반도체 약세 속 바이오 강세 — 삼성바이오로직스 +4.29% (10:09)"
    ],
    "tiles": [
     {
      "label": "글로벌 CDMO 경쟁",
      "value": "론자·후지필름 증설",
      "sub": "미국 중국 견제 → 중국 밖 위탁생산 수요↑"
     },
     {
      "label": "계약 규모",
      "value": "2,738억원",
      "sub": "기존 935억 → +1,803억 (매출 6.01%)"
     },
     {
      "label": "계약 기간",
      "value": "2031.12.31까지",
      "sub": "2026.10.2 시작 · 유럽 제약사(비공개)"
     }
    ],
    "footnote": "출처: DART 단일판매·공급계약 공시(12/29) · 아이뉴스24·연합뉴스·뉴시스 · 네이버 금융 실시간(10:09) / 해외 IB 목표가·컨센서스 미확인",
    "evidence": [
     {
      "label": "DART 공시",
      "text": "삼성바이오로직스는 유럽 소재 제약사와 2026-10-02 체결한 의약품 CMO 계약금액을 934.79억원(6,875만4532달러)에서 2,737.73억원(2억136만2590달러)으로 증액했다고 12/29 공시. 최초 공시 시점 매매기준율 1,359.60원 적용, 2025년 연결매출의 6.01%, 계약기간 2031-12-31까지.",
      "source": "DART·연합뉴스·뉴시스 (12/29)"
     },
     {
      "label": "임단협 잠정합의",
      "text": "노사가 임금 평균 6.2% 인상(기본 4.1% + 성과 2.1%), 타결금 상여기초 200%, 보상 협의체 구성을 담은 잠정합의안 마련. 12/29부터 조합원 찬반투표에 들어가 12/30 마감 — 부결 시 집행부 총사퇴.",
      "source": "연합뉴스·아이뉴스24 (12/29)"
     },
     {
      "label": "글로벌 CDMO 경쟁",
      "text": "미국의 중국 바이오산업 견제로 글로벌 제약사가 중국 밖 위탁생산처를 찾는 가운데 론자는 독일 머크 미국 CDMO 시설 5곳 인수, 후지필름은 2028년까지 생산능력 75만리터 이상 확대 계획. 파업 리스크 해소 여부가 수주에 변수.",
      "source": "아이뉴스24 (12/29)"
     }
    ],
    "ruler": {
     "min": 1430000,
     "max": 1620000,
     "current": 1530000,
     "currentLabel": "1,530,000원",
     "zones": [
      {
       "kind": "break",
       "from": 1437000,
       "to": 1450000
      },
      {
       "kind": "support",
       "from": 1480000,
       "to": 1481000
      },
      {
       "kind": "resist",
       "from": 1560000,
       "to": 1578000
      },
      {
       "kind": "above",
       "from": 1600000,
       "to": 1620000
      }
     ]
    },
    "support": {
     "value": "1,480,000~1,481,000원",
     "note": "오늘 저가 1,480,000 · 시가 1,481,000",
     "break": "무너지면 1,465,000원 (전일 종가) · 1,437,000원 (12/29 저가)"
    },
    "resist": {
     "value": "1,560,000~1,578,000원",
     "note": "11/5~11/9 고점",
     "break": "넘으면 1,600,000원"
    },
    "points": [
     "이미 +4% 오른 자리 — 1,480,000~1,481,000원 지지 확인 전에는 따라 들어가지 마세요",
     "패스 조건: 1,465,000원(전일 종가) 이탈이면 오늘 갭 상승분 무효 — 오늘은 건너뛰기",
     "오늘 찬반투표 결과가 관건 — 가결 시 파업 리스크 해소, 부결 시 교섭 재개 우려",
     "이런 변동성 장에선 오르내림 다 보는 해외선물(나스닥·오일·골드) 양방향 관점도 같이 체크하세요"
    ],
    "risks": [
     "12/29 공시는 신규 계약이 아니라 기존 계약(10/2 체결)의 금액 확정·증액 공시다. 계약 상대·품목은 비공개.",
     "임단협 잠정합의안 찬반투표가 12/30 마감 — 부결 시 노조 집행부 총퇴사·교섭 재개 우려.",
     "오늘 +4.29% 상승분이 단기 재료 소화로 되돌려질 수 있다. 전일 종가 1,467,000원 이탈 시 무효.",
     "해외 IB 목표가·컨센서스는 이번 확인에서 미확인."
    ],
    "sourceNote": "출처: DART 단일판매·공급계약 공시(12/29)·연합뉴스·뉴시스·아이뉴스24·네이버 금융 실시간(12/30 10:09) / 해외 IB 목표가·컨센서스 미확인",
    "warn": "※ 주의: 12/29 공시는 기존 계약의 금액 확정 · 임단협 찬반투표 12/30 마감 · 투자 참고 자료(수익 보장 아님)",
    "levels": {
     "baseNote": "전일 종가 1,467,000원 대비 +4.29%",
     "supportNote": "오늘 저가 1,480,000 · 시가 1,481,000",
     "resistNote": "11/5~11/9 고점 · 넘으면 1,600,000원",
     "stamp": "12/30 10:09",
     "prevClose": "1,467,000원"
    },
    "live": {
     "quoteCode": "207940",
     "base": 1530000,
     "supportLow": 1480000,
     "supportHigh": 1481000,
     "resistLow": 1560000,
     "resistHigh": 1578000,
     "aboveHigh": 1600000,
     "breakLow": 1437000,
     "source": "네이버 금융"
    }
   },
   {
    "key": "lgenergy",
    "rank": 2,
    "name": "LG에너지솔루션",
    "ticker": "373220",
    "market": "KOSPI · 국내주식",
    "badgeText": "컬쳐캐피탈 × GSI · VIP 분석카드 · 2026.12.30 · 국내주식 ② VIP",
    "price": "367,000원",
    "priceKrw": "",
    "change": "+3.53%",
    "changeDir": "up",
    "asOf": "2026-12-30 10:09 기준",
    "tagline": "中 배터리 생산능력 조절 + ESS 기대 — 2차전지 대형주 강세",
    "image": "/static_vip_cards/vip_card_lgenergy.webp",
    "imageAlt": "컬쳐캐피탈 VIP 분석카드 · LG에너지솔루션",
    "reason": "중국 공업정보화부 배터리 생산능력 조절·수출 환급 폐지 방침 + 외국인 반도체 순매도 자금의 2차전지 유입 — 2차전지 대형주 강세",
    "intent": "중국 공업정보화부가 12/25~26 전국공업정보화업무회의에서 태양광·리튬배터리 생산능력 조절을 2027년 중점과제로 제시하고 내년 1월 1일부터 EV·ESS용 배터리 수출 부가가치세 환급을 폐지한다. 전일 외국인이 삼성전자·SK하이닉스를 7,000억원 넘게 순매도한 자금 일부가 2차전지·바이오로 유입됐고, 오늘도 반도체 약세 속 2차전지가 강세다.",
    "why": [
     "중국 공업정보화부, 12/25~26 회의에서 태양광·리튬배터리 **생산능력 조절**을 2027년 중점과제로 제시 — 내년 1월 1일부터 EV·ESS 배터리 수출 부가가치세 환급 폐지",
     "어제(12/29) 외국인 삼성전자·SK하이닉스 **7,000억원+ 순매도** 자금 일부가 2차전지·바이오로 유입 — 오늘도 반도체 약세 속 2차전지 강세(에코프로머티 +16%·에코프로비엠 +7%대)"
    ],
    "tiles": [
     {
      "label": "中 정책",
      "value": "생산능력 조절",
      "sub": "2027년 중점과제 · 12/25~26 회의"
     },
     {
      "label": "수출 환급 폐지",
      "value": "2027-01-01",
      "sub": "EV·ESS용 리튬이온배터리 부가가치세 환급"
     },
     {
      "label": "글로벌 배터리 가격",
      "value": "kWh당 $117",
      "sub": "블룸버그NEF · 中 ESS 판매 11월 +86%"
     }
    ],
    "footnote": "출처: 한국경제(12/27)·글로벌이코노믹(12/27)·코인피드(12/30)·네이버 금융(10:09) / 개별 목표가·컨센서스 미확인",
    "evidence": [
     {
      "label": "중국 정책",
      "text": "중국 공업정보화부(MIIT)는 12/25~26 전국공업정보화업무회의에서 2027년 중점과제로 태양광·리튬배터리 생산능력 조절을 명시. 내년 1월 1일부터 EV·ESS용 리튬이온배터리 수출 부가가치세 환급 폐지, 9월부터 리튬배터리 소비세 2%→4%.",
      "source": "한국경제·글로벌이코노믹 (12/27)"
     },
     {
      "label": "수급",
      "text": "12/29 외국인이 삼성전자·SK하이닉스를 7,000억원 넘게 순매도했고 그 자금 일부가 2차전지·바이오로 유입. LG에너지솔루션은 12/29 3%대 상승 마감, 12/30 09:50에도 2차전지 강세(에코프로머티 +16.6%·에코프로비엠 +7.8%)가 이어졌다.",
      "source": "코인피드·헤지나루 (12/30 09:50)"
     },
     {
      "label": "글로벌 배터리 수요",
      "text": "블룸버그NEF: LFP 셀 공급 제약으로 세계 배터리팩 가중평균 가격이 실질 기준 5% 오른 kWh당 117달러. 중국 11월 ESS용 배터리 판매 84.4GWh(+86% YoY), 수출 23.1GWh(+111%).",
      "source": "글로벌이코노믹 (12/27)"
     }
    ],
    "ruler": {
     "min": 330000,
     "max": 400000,
     "current": 367000,
     "currentLabel": "367,000원",
     "zones": [
      {
       "kind": "break",
       "from": 336000,
       "to": 340000
      },
      {
       "kind": "support",
       "from": 351500,
       "to": 354500
      },
      {
       "kind": "resist",
       "from": 374000,
       "to": 376000
      },
      {
       "kind": "above",
       "from": 386500,
       "to": 395000
      }
     ]
    },
    "support": {
     "value": "351,500~354,500원",
     "note": "오늘 저가 351,500 · 전일 종가 354,500",
     "break": "무너지면 336,000~340,000원 (12/24·12/28 저가)"
    },
    "resist": {
     "value": "374,000~376,000원",
     "note": "9/4~9/16 고점",
     "break": "넘으면 386,500~395,000원 (10/26~28 고점)"
    },
    "points": [
     "시가(352,000원)에서 +4%대 — 352,000원 지지 확인 전에는 따라 들어가지 마세요",
     "패스 조건: 351,500원(오늘 저가) 이탈이면 오늘 상승분 반납 — 패스",
     "중국 정책은 방침 발표 단계 — 구체적인 감산 규모·시점은 아직 미확정",
     "이런 변동성 장에선 오르내림 다 보는 해외선물(나스닥·오일·골드) 양방향 관점도 같이 체크하세요"
    ],
    "risks": [
     "중국의 생산능력 조절은 방침 발표 단계로 구체적 감산 규모·기업별 할당량은 미공개.",
     "중국 CATL·BYD 점유율(중국 내 11월 61%+)이 더 커질 수 있어 K배터리 반사이익은 아직 불확실.",
     "오늘 시가 352,000원에서 +4%대 상승 — 351,500원 이탈 시 당일 상승분 반납.",
     "개별 목표가·컨센서스는 이번 확인에서 미확인."
    ],
    "sourceNote": "출처: 한국경제·글로벌이코노믹(12/27)·코인피드(12/30)·헤지나루(09:50)·네이버 금융 실시간(12/30 10:09) / 개별 목표가·컨센서스 미확인",
    "warn": "※ 주의: 中 생산능력 조절은 방침 단계(구체 감산 미확정) · 투자 참고 자료(수익 보장 아님)",
    "levels": {
     "baseNote": "전일 종가 354,500원 대비 +3.53%",
     "supportNote": "오늘 저가 351,500 · 전일 종가 354,500",
     "resistNote": "9/4~9/16 고점 · 넘으면 386,500~395,000원",
     "stamp": "12/30 10:09",
     "prevClose": "354,500원"
    },
    "live": {
     "quoteCode": "373220",
     "base": 367000,
     "supportLow": 351500,
     "supportHigh": 354500,
     "resistLow": 374000,
     "resistHigh": 376000,
     "aboveHigh": 386500,
     "breakLow": 336000,
     "source": "네이버 금융"
    }
   }
  ]
 },
 {
  "key": "coin",
  "label": "🪙 코인 (고래·ETF)",
  "picks": [
   {
    "key": "near",
    "rank": 1,
    "name": "니어프로토콜",
    "ticker": "NEAR",
    "market": "글로벌 · 코인 (바이낸스)",
    "badgeText": "컬쳐캐피탈 × GSI · VIP 분석카드 · 2026.12.30 · 코인 ① 공개",
    "price": "$2.32 (약 3,124원)",
    "priceKrw": "",
    "change": "+5.80% (24h)",
    "changeDir": "up",
    "asOf": "2026-12-30 10:09 기준",
    "tagline": "글로벌 24h +5.80% — BTC -1.8% 약세 속 NEAR Intents 성장",
    "image": "/static_vip_cards/vip_card_near.webp",
    "imageAlt": "컬쳐캐피탈 VIP 분석카드 · 니어프로토콜 (NEAR)",
    "reason": "NEAR Intents 누적 스왑 $46.53B·12월 $4.72B로 11월 추월 + 수수료 바이백 — BTC -1.78% 약세 속 바이낸스 24h +5.80%",
    "intent": "NEAR Intents 누적 스왑이 $46.53B를 넘었고 12월 스왑 $4.72B(12/28까지)로 11월 전체($4.34B)를 이미 추월했다. 수수료 일부로 NEAR를 바이백(약 $2M/30일)한다. 비트코인이 -1.78%, 글로벌 시총이 -4.2% 빠진 가운데 바이낸스 24h +5.80%, 선물 거래 $230M(7일 평균의 1.4배)로 종목 특유의 수급이 붙었다.",
    "why": [
     "NEAR Intents 누적 스왑 **$46.53B** 돌파 — 12월 $4.72B(12/28까지)로 11월 전체($4.34B)를 이미 추월. 수수료 일부로 NEAR 바이백(약 $2M/30일)",
     "비트코인 -1.78%·글로벌 시총 -4.2% 약세 속 **+5.80%(24h)** — 바이낸스 선물 24h 거래 $230M, 숏 청산 $390.8K vs 롱 $352.6K"
    ],
    "tiles": [
     {
      "label": "NEAR Intents 누적 스왑",
      "value": "$46.53B",
      "sub": "12월 $4.72B · 11월 $4.34B 추월"
     },
     {
      "label": "수수료 바이백",
      "value": "약 $2M / 30일",
      "sub": "수수료 일부로 NEAR 매입"
     },
     {
      "label": "바이낸스 24h 거래량",
      "value": "$230M",
      "sub": "7일 평균의 1.4배 · 숏 청산 $390.8K"
     }
    ],
    "footnote": "출처: 바이낸스 공개 시세(10:09 KST) · NEAR Revenue Dashboard(BSC News 12/29) · CoinGecko·LunarCrush · perpguard / 업비트 오늘 +1.59% (3,122원)",
    "evidence": [
     {
      "label": "NEAR Intents 성장",
      "text": "NEAR Intents 누적 스왑 $46.53B. 12월 스왑 $4.72B(12/28까지)로 11월($4.34B)·10월($4.20B)을 넘어섰고, 누적 수수료 $77.04M·30일 고유 사용자 122만 명.",
      "source": "NEAR Revenue Dashboard · BSC News (12/29)"
     },
     {
      "label": "바이낸스 수급",
      "text": "바이낸스 24h +5.80%($2.315), 선물 거래 $230.42M(7일 평균의 1.4배). 숏 청산 $390.8K vs 롱 청산 $352.6K, 미결제약정은 -1.5%로 거의 변동 없음. 같은 시간 BTC -1.7%.",
      "source": "perpguard·CapTicker (12/30 00:55 UTC)"
     },
     {
      "label": "바이백·위험 요인",
      "text": "NEAR 수수료 일부로 NEAR를 매입(약 $2M/30일). 한편 공식 발표·상장·언락·대형 이체는 확인되지 않았고, 가격 급등 후 양방향 고레버리지 청산가가 가까워 변동성 주의.",
      "source": "LunarCrush(CoinGecko 인용)·CapTicker (12/30)"
     }
    ],
    "ruler": {
     "min": 2833.4,
     "max": 3508.1,
     "current": 3123.5,
     "currentLabel": "3,122원",
     "zones": [
      {
       "kind": "break",
       "from": 2927.9,
       "to": 2941.4
      },
      {
       "kind": "support",
       "from": 3062.8,
       "to": 3116.8
      },
      {
       "kind": "resist",
       "from": 3238.2,
       "to": 3319.2
      },
      {
       "kind": "above",
       "from": 3440.6,
       "to": 3467.6
      }
     ]
    },
    "support": {
     "value": "$2.27~2.31",
     "note": "약 3,063~3,117원 · 오늘 저가·시가 $2.281 · 20일선 $2.309",
     "break": "약 3,063~3,117원 · 무너지면 $2.17~2.18 (약 2,928원)"
    },
    "resist": {
     "value": "$2.40~2.46",
     "note": "약 3,238~3,319원 · 12/15~19 고점대 $2.371~2.464",
     "break": "약 3,238~3,319원 · 넘으면 $2.55 (약 3,441원)"
    },
    "points": [
     "시가($2.281)에서 +1.5% — $2.28 지지 확인 전에는 따라 들어가지 마세요",
     "패스 조건: $2.17~2.18(12/27·29 저가) 이탈이면 오늘 반등 무효 — 패스",
     "글로벌 시장 -4.2%·BTC -1.8% 약세 — 알트 수급이 하루 만에 꺾일 수 있음",
     "이런 변동성 장에선 오르내림 다 보는 해외선물(나스닥·오일·골드) 양방향 관점도 같이 체크하세요"
    ],
    "risks": [
     "글로벌 암호화폐 시가총액 24h -4.2%, BTC -1.78% 약세장 — 알트 수급 변동성.",
     "공식 발표·상장·언락·대형 이체 등 가격 급등을 설명하는 뉴스는 미확인(수급·펀더멘털 데이터 기준).",
     "가격 급등 후 양쪽 고레버리지 청산가가 가까워 짧은 변동성 주의.",
     "카드 가격·등락은 바이낸스 글로벌 기준, 원화는 1,349.25원/달러 환산 — 업비트 국내 시세와 소폭 차이."
    ],
    "sourceNote": "출처: 바이낸스 공개 시세(12/30 10:09 KST)·NEAR Revenue Dashboard(BSC News 12/29)·CoinGecko·LunarCrush·perpguard·CapTicker / 업비트 오늘 +1.59%(3,122원)",
    "warn": "※ 주의: 암호화폐 변동성 · 가격·등락은 바이낸스 글로벌 기준(원화는 1,349.25원/달러 환산) · 투자 참고 자료(수익 보장 아님)",
    "levels": {
     "baseNote": "바이낸스 24h +5.80% · 업비트 오늘 +1.59%",
     "supportNote": "약 3,063~3,117원 · 오늘 저가·시가 $2.281 · 20일선 $2.309",
     "resistNote": "약 3,238~3,319원 · 12/15~19 고점대 $2.371~2.464 · 넘으면 $2.55",
     "stamp": "12/30 10:09",
     "prevClose": "$2.280"
    },
    "live": {
     "quoteCode": "KRW-NEAR",
     "base": 3123.5,
     "supportLow": 3062.8,
     "supportHigh": 3116.8,
     "resistLow": 3238.2,
     "resistHigh": 3319.2,
     "aboveHigh": 3440.6,
     "breakLow": 2927.9,
     "source": "업비트 (Upbit) · 실시간 KRW"
    }
   },
   {
    "key": "strk",
    "rank": 2,
    "name": "스타크넷",
    "ticker": "STRK",
    "market": "글로벌 · 코인 (바이낸스)",
    "badgeText": "컬쳐캐피탈 × GSI · VIP 분석카드 · 2026.12.30 · 코인 ② VIP",
    "price": "$0.0599 (약 81원)",
    "priceKrw": "",
    "change": "+8.43% (24h)",
    "changeDir": "up",
    "asOf": "2026-12-30 10:09 기준",
    "tagline": "ZK 섹터 최강 — 양자내성 L1·비트코인 병합채굴 기대",
    "image": "/static_vip_cards/vip_card_strk.webp",
    "imageAlt": "컬쳐캐피탈 VIP 분석카드 · 스타크넷 (STRK)",
    "reason": "정산을 자체 양자내성 L1으로 전환 계획 + 비트코인 병합채굴 비구속 투표 91% 지지 — 가장 강한 ZK 섹터(+5.6%)에서 바이낸스 24h +8.43%",
    "intent": "Starknet이 정산을 이더리움에서 자체 L1(양자내성 암호 + 비트코인 병합채굴)으로 옮기는 계획을 공개했다. 비구속 투표는 12/27 기준 91% 지지, 12/29 마감, StarkWare는 2027년 1분기 메인넷을 목표로 한다. 오늘 가장 강한 섹터는 ZK(+5.6%)이며 글로벌 시장 -4.2% 속 STRK는 바이낸스 24h +8.43%, 선물 OI +18.6%, 숏 청산 $1.7M로 강했다.",
    "why": [
     "Starknet, 정산을 이더리움→**자체 L1**으로 전환 계획 공개 — 양자내성 암호 + 비트코인 병합채굴(채굴자에 STRK 보상). 12/27 기준 91% 지지, 12/29 비구속 투표 마감 · 메인넷 2027년 1분기 목표",
     "오늘 가장 강한 섹터는 **ZK(+5.6%)** — 글로벌 시장 -4.2%·BTC -1.8% 속 +8.43%(24h). 선물 OI +18.6%($165.5M), 숏 청산 $1.7M vs 롱 $0.77M"
    ],
    "tiles": [
     {
      "label": "양자내성 L1 제안",
      "value": "찬성 91%",
      "sub": "12/29 비구속 투표 · 메인넷 2027 Q1 목표"
     },
     {
      "label": "선물 미결제약정(OI)",
      "value": "+18.6%",
      "sub": "$165.5M · 바이낸스 23.2%"
     },
     {
      "label": "24h 숏 청산",
      "value": "$1.7M",
      "sub": "롱 $0.77M · 숏 쏠림 청산"
     }
    ],
    "footnote": "출처: 바이낸스 공개 시세(10:09 KST) · CoinMarketCap CMC AI · CoinVictor(12/30 07:05 CST) · cryptobubbles / 업비트 오늘 +2.28% (80.8원)",
    "evidence": [
     {
      "label": "정산 L1 전환 계획",
      "text": "Starknet이 이더리움 정산을 자체 양자내성 L1으로 옮기는 계획을 공개. 비트코인 채굴자에게 STRK를 지급하는 병합채굴 방식으로 체인을 보안하며, 비구속 투표는 12/27 기준 91% 지지·12/29 마감. StarkWare는 2027년 1분기 메인넷 목표.",
      "source": "CoinMarketCap CMC AI·alphio (12/29)"
     },
     {
      "label": "선물 수급·청산",
      "text": "STRK 선물 미결제약정 $165.5M(+18.6%), 바이낸스 23.2%·바이비트 15.7%. 24h 숏 청산 $1.7M vs 롱 $0.77M(12h 기준 숏 $1.6M vs 롱 $0.54M)로 숏 쏠림 청산이 상승을 키웠다.",
      "source": "CoinVictor (12/30 07:05 CST)"
     },
     {
      "label": "섹터·시장 대비",
      "text": "오늘 가장 강한 섹터는 ZK(+5.6%), 가장 약한 섹터는 퍼페추얼(-5.7%). 글로벌 시총 -4.2%·BTC -1.78% 속 STRK 바이낸스 24h +8.43%로 종목 특유의 움직임.",
      "source": "cryptobubbles·바이낸스 (12/30)"
     }
    ],
    "ruler": {
     "min": 67.46,
     "max": 94.45,
     "current": 80.84,
     "currentLabel": "80.8원",
     "zones": [
      {
       "kind": "break",
       "from": 72.45,
       "to": 74.21
      },
      {
       "kind": "support",
       "from": 78.26,
       "to": 79.2
      },
      {
       "kind": "resist",
       "from": 82.98,
       "to": 86.22
      },
      {
       "kind": "above",
       "from": 90.4,
       "to": 92.14
      }
     ]
    },
    "support": {
     "value": "$0.0580~0.0587",
     "note": "약 78~79원 · 오늘 저가 $0.05838 · 시가 $0.05868",
     "break": "약 78~79원 · 무너지면 $0.0537~0.0550 (약 72~74원)"
    },
    "resist": {
     "value": "$0.0615~0.0639",
     "note": "약 83~86원 · 12/29 고점 $0.06146 · 12/26 고점 $0.06387",
     "break": "약 83~86원 · 넘으면 $0.067~0.0684 (약 90~92원)"
    },
    "points": [
     "시가($0.05868)에서 +2% — $0.0584 지지 확인 전에는 따라 들어가지 마세요",
     "패스 조건: $0.0537~0.0550(12/28~29 저가) 이탈이면 오늘 반등 무효 — 패스",
     "비구속 투표 결과는 참고 지표 — 메인넷(2027 Q1 목표)까지 실제 개발·일정 확인 필요",
     "이런 변동성 장에선 오르내림 다 보는 해외선물(나스닥·오일·골드) 양방향 관점도 같이 체크하세요"
    ],
    "risks": [
     "비구속 투표(91% 지지)는 참고 지표이며, 메인넷 출시는 2027년 1분기 목표로 아직 계획 단계.",
     "숏 청산 쏠림($1.7M)으로 오른 성격 — 숏 청산이 끝나면 탄력이 약해질 수 있다.",
     "글로벌 시장 -4.2% 약세·ZK 섹터 수급 변동성.",
     "카드 가격·등락은 바이낸스 글로벌 기준, 원화는 1,349.25원/달러 환산 — 업비트 국내 시세와 소폭 차이."
    ],
    "sourceNote": "출처: 바이낸스 공개 시세(12/30 10:09 KST)·CoinMarketCap CMC AI·CoinVictor(12/30 07:05 CST)·cryptobubbles·alphio / 업비트 오늘 +2.28%(80.8원)",
    "warn": "※ 주의: 비구속 투표·메인넷 일정은 계획 단계 · 숏 청산 쏠림 변동성 · 가격은 바이낸스 글로벌 기준 · 투자 참고 자료(수익 보장 아님)",
    "levels": {
     "baseNote": "바이낸스 24h +8.43% · 업비트 오늘 +2.28%",
     "supportNote": "약 78~79원 · 오늘 저가 $0.05838 · 시가 $0.05868",
     "resistNote": "약 83~86원 · 12/29 고점 $0.06146 · 12/26 고점 $0.06387 · 넘으면 $0.067~0.0684",
     "stamp": "12/30 10:09",
     "prevClose": "$0.05870"
    },
    "live": {
     "quoteCode": "KRW-STRK",
     "base": 80.84,
     "supportLow": 78.26,
     "supportHigh": 79.2,
     "resistLow": 82.98,
     "resistHigh": 86.22,
     "aboveHigh": 90.4,
     "breakLow": 72.45,
     "source": "업비트 (Upbit) · 실시간 KRW"
    }
   }
  ]
 }
]


def _vip_cards_viewer(auth):
    """현재 요청자 기준 카드 공개 범위. 고객은 DB 누적 랏수(vip, 100랏+)만 전체 공개."""
    role = str(auth.get("role") or "")
    is_vip = True if role != "customer" else bool(auth.get("vip"))
    cur = float(auth.get("curLots") or 0.0)
    level = "Lv.3" if is_vip else ("Lv.2" if cur > 0 else "Lv.1")
    return {"role": role, "vip": is_vip, "level": level, "full": is_vip}


def _vip_overseas_tab_for_viewer(tab, entitled):
    """등급별 카드 응답. 권한이 없으면 2번 이하는 rank·locked·market 만 남기고 전부 제거한다."""
    out = {"key": tab["key"], "label": tab.get("label") or "", "picks": []}
    for p in tab.get("picks") or []:
        rank = int(p.get("rank") or 0)
        if entitled or rank == 1:
            q = copy.deepcopy(p)
            fn = os.path.basename(str(q.get("image") or ""))
            q["image"] = _vip_card_signed_url(fn, entitled=entitled)
            q["locked"] = False
            out["picks"].append(q)
        else:
            out["picks"].append({"rank": rank, "locked": True, "market": p.get("market") or ""})
    return out


@app.get("/api/master/vip-overseas")
def api_master_vip_overseas():
    """마스터 전용 컬쳐캐피탈 VIP 분석카드 + VIP 브리핑 데이터 (X-Master-Pin 필수)."""
    g = _radar_guard()
    if g is not None:
        return g
    tabs = [_vip_overseas_tab_for_viewer(t, True) for t in VIP_OVERSEAS_TABS]
    return jsonify(ok=True, title=VIP_CARDS_TITLE, asOf=VIP_OVERSEAS_AS_OF, fxRate=VIP_OVERSEAS_FX_KRW, tabs=tabs)


@app.get("/api/vip-cards")
def api_vip_cards():
    """전 회원 컬쳐캐피탈 VIP 분석카드 (마스터·직원·활성 고객).
    - 일반·거래회원(Lv.1·Lv.2): 1번 카드만 이미지·제목·가격·브리핑 반환, 2번 이하는 locked:true 플레이스홀더만
    - VIP(Lv.3)·마스터·직원: 2장 전체 + 브리핑 + 서명된 카드 이미지 URL
    - 무인증·미리보기 토큰 단독: 401
    """
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    market = (request.args.get("market") or "").strip().lower()
    if market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    viewer = _vip_cards_viewer(auth)
    tab = next((t for t in VIP_OVERSEAS_TABS if t["key"] == market), None)
    if tab is None:
        return jsonify(ok=False, error="표시할 카드가 없습니다."), 404
    view = _vip_overseas_tab_for_viewer(tab, viewer["full"])
    return jsonify(
        ok=True,
        title=VIP_CARDS_TITLE,
        market=market,
        marketLabel="국내주식" if market == "kr" else "코인",
        asOf=VIP_OVERSEAS_AS_OF,
        fxRate=VIP_OVERSEAS_FX_KRW,
        viewer=viewer,
        lockedCount=sum(1 for p in view["picks"] if p.get("locked")),
        picks=view["picks"],
    )

# ===========================================================================
# 컬쳐캐피탈 VIP 분석카드 · 실시간 라이브 카드 폴링 API (2026-12-29)
# - GET /api/vip-cards/live?market=kr|coin  (마스터·직원·활성 고객 · 무인증/미리보기 401)
# - 기존 실시간 시세 fetch(_radar_live_quotes: 네이버 금융 / 업비트 공개 API · 10초 TTL 캐시) 재사용
# - 브라우저는 12초 간격으로 폴링 → 현재가 · 당일 등락률 · 기준가 대비 ±% · 게이지 핀 위치 ·
#   방어선 지지 중 / 방어선 이탈 / 막힐 자리 도달 / 돌파 상태 배지 · LIVE HH:MM:SS 갱신
# - 보안: 비VIP(Lv.1·Lv.2) 응답은 2번 이하 카드를 {"rank":N,"locked":true,"market":"..."} 만 남기고
#   종목명·코드·현재가·기준가·방어선·막힐 자리·이슈 문구 전부 서버 JSON 단계에서 제거한다.
# ===========================================================================
VIP_LIVE_POLL_SECONDS = 12
VIP_LIVE_TTL = 10


def _vip_live_signed_pct(v, digits=2):
    try:
        f = float(v)
    except Exception:
        return "-"
    txt = ("%." + str(int(digits)) + "f%%") % abs(f)
    if f > 0:
        return "+" + txt
    if f < 0:
        return "-" + txt
    return txt


def _vip_live_item(pick, quote, now_kst):
    lv = pick.get("live") or {}
    base = float(lv.get("base") or 0)
    sup_lo = float(lv.get("supportLow") or 0)
    sup_hi = float(lv.get("supportHigh") or 0)
    res_lo = float(lv.get("resistLow") or 0)
    res_hi = float(lv.get("resistHigh") or 0)
    above_hi = float(lv.get("aboveHigh") or 0)
    break_lo = float(lv.get("breakLow") or 0)
    ruler = pick.get("ruler") or {}
    rmin = float(ruler.get("min") or 0)
    rmax = float(ruler.get("max") or 0)
    code = str(lv.get("quoteCode") or pick.get("ticker") or "")
    q = quote or {}
    cur = _radar_num(q.get("price"))
    live = bool(cur and cur > 0 and base > 0)
    open_px = 0.0
    open_pct = 0.0
    max_open_pct = 0.0
    max_base_pct = 0.0
    target_touched = False
    if live:
        cur = float(cur)
        hi = _radar_num(q.get("high")) or cur
        lo = _radar_num(q.get("low")) or cur
        open_px = float(_radar_num(q.get("open")) or 0.0)
        day_pct = _radar_num(q.get("chgPct"))
        day_pct = float(day_pct) if day_pct is not None else 0.0
        if day_pct > 0.0005:
            day_dir = "up"
        elif day_pct < -0.0005:
            day_dir = "down"
        else:
            day_dir = "flat"
        # 당일 고가가 '막힐 자리' 하단(target_lo) 이상을 1회라도 터치하면 목표가 터치 · 청산 완료
        target_touched = bool(res_lo > 0 and hi >= res_lo - 1e-9)
        max_base_pct = (hi - base) / base * 100.0 if base else 0.0
        if open_px > 0:
            open_pct = (cur - open_px) / open_px * 100.0
            max_open_pct = (hi - open_px) / open_px * 100.0
        else:
            max_open_pct = max_base_pct
        if target_touched:
            status_code, status_tone = "target_hit", "hit"
            # 2026-12-30 캡틴 지시: 목표가 터치 괄호 퍼센트는 시가 대비가 아니라 포착가(base) 기준(장중 최고 도달)
            status_badge = "✅ 목표가 터치 · 청산 완료 (" + _vip_live_signed_pct(max_base_pct, 2) + ")"
            status_msg = "청산 완료 · 추가 진입 대기"
        elif cur < sup_lo - 1e-9:
            status_code, status_badge, status_tone, status_msg = "breakdown", "방어선 이탈", "down", "방어선 이탈 · 리스크 관리"
        elif cur > res_hi + 1e-9:
            status_code, status_badge, status_tone, status_msg = "breakout", "돌파", "up", "막힐 자리 돌파 · 추세 확인"
        elif cur >= res_lo - 1e-9:
            status_code, status_badge, status_tone, status_msg = "resist", "막힐 자리 도달", "hot", "막힐 자리 도달 · 돌파 확인"
        else:
            status_code, status_badge, status_tone, status_msg = "support", "방어선 지지 중", "ok", "방어선 위 유지 중"
        vs_base = (cur - base) / base * 100.0
    else:
        cur = hi = lo = 0.0
        day_pct = 0.0
        day_dir = "flat"
        vs_base = 0.0
        status_code, status_badge, status_tone, status_msg = "waiting", "시세 확인 중", "wait", "실시간 시세 확인 중"
    if rmax > rmin:
        pin_val = cur if live else float(ruler.get("current") or base or rmin)
        pin_pct = max(0.0, min(100.0, (pin_val - rmin) / (rmax - rmin) * 100.0))
    else:
        pin_pct = 50.0
    cur_lbl = (_vsc_fmt_krw(cur) if live else str(pick.get("price") or "-"))
    return {
        "key": pick.get("key"),
        "rank": int(pick.get("rank") or 0),
        "ticker": pick.get("ticker") or "",
        "quoteCode": code,
        "name": pick.get("name"),
        "market": pick.get("market") or "",
        "locked": False,
        "live": live,
        "quoteSource": q.get("source") or lv.get("source") or "",
        "timeLabel": now_kst.strftime("%H:%M:%S"),
        "generatedAtKst": now_kst.strftime("%Y-%m-%d %H:%M:%S"),
        "currentPrice": round(cur, 2) if live else None,
        "currentLabel": cur_lbl,
        "dayChangePct": round(day_pct, 2),
        "dayChangePctText": _vip_live_signed_pct(day_pct, 2),
        "dayChangeDir": day_dir,
        "vsBasePct": round(vs_base, 2),
        "vsBasePctText": _vip_live_signed_pct(vs_base, 1),
        "openPrice": round(open_px, 2) if (live and open_px > 0) else None,
        "openLabel": _vsc_fmt_krw(open_px) if (live and open_px > 0) else "-",
        "openChangePct": round(open_pct, 2),
        "openChangePctText": _vip_live_signed_pct(open_pct, 2),
        "maxOpenPct": round(max_open_pct, 2),
        "maxOpenPctText": _vip_live_signed_pct(max_open_pct, 2),
        "maxBasePct": round(max_base_pct, 2),
        "maxBasePctText": _vip_live_signed_pct(max_base_pct, 2),
        "highPrice": round(hi, 2) if live else None,
        "lowPrice": round(lo, 2) if live else None,
        "highLabel": _vsc_fmt_krw(hi) if live else "-",
        "lowLabel": _vsc_fmt_krw(lo) if live else "-",
        "basePrice": base,
        "supportLow": sup_lo, "supportHigh": sup_hi,
        "resistLow": res_lo, "resistHigh": res_hi,
        "aboveHigh": above_hi, "breakLow": break_lo,
        "rulerMin": rmin, "rulerMax": rmax,
        "pinPct": round(pin_pct, 2),
        "targetTouched": bool(target_touched),
        "statusCode": status_code,
        "statusBadge": status_badge,
        "statusTone": status_tone,
        "statusMessage": status_msg,
    }

def _vip_live_build_response(market, full=True, now_kst=None):
    now_kst = now_kst or datetime.now(KST)
    tab = next((t for t in VIP_OVERSEAS_TABS if t["key"] == market), None)
    picks = (tab or {}).get("picks") or []
    codes = []
    for p in picks:
        c = str((p.get("live") or {}).get("quoteCode") or "")
        if c:
            codes.append(c)
    quotes = _radar_live_quotes(market, sorted(set(codes))) if codes else {}
    items = []
    locked_count = 0
    for p in picks:
        rank = int(p.get("rank") or 0)
        if not full and rank != 1:
            items.append({"rank": rank, "locked": True, "market": p.get("market") or ""})
            locked_count += 1
            continue
        code = str((p.get("live") or {}).get("quoteCode") or "")
        items.append(_vip_live_item(p, quotes.get(code) or {}, now_kst))
    live_n = sum(1 for it in items if it.get("live"))
    return {
        "market": market,
        "marketLabel": "국내주식" if market == "kr" else "코인",
        "asOf": VIP_OVERSEAS_AS_OF,
        "generatedAtKst": now_kst.strftime("%Y-%m-%d %H:%M:%S KST"),
        "generatedTimeKst": now_kst.strftime("%H:%M:%S"),
        "cacheSeconds": VIP_LIVE_TTL,
        "pollSeconds": VIP_LIVE_POLL_SECONDS,
        "liveAvailable": bool(live_n),
        "liveCount": live_n,
        "lockedCount": locked_count,
        "quoteSource": "네이버 금융" if market == "kr" else "업비트 (Upbit)",
        "items": items,
    }


@app.get("/api/vip-cards/live")
def api_vip_cards_live():
    """전 회원 컬쳐캐피탈 VIP 분석카드 · 실시간 라이브 카드 폴링(12초)."""
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    market = (request.args.get("market") or "").strip().lower()
    if market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    viewer = _vip_cards_viewer(auth)
    payload = _vip_live_build_response(market, viewer["full"])
    return jsonify(ok=True, viewer=viewer, **payload)


# ===========================================================================
# 컬쳐캐피탈 VIP 분석카드 · 텔레그램 전원 발송 (2026-12-30 캡틴 지시)
# - GET  /api/master/vip-cards/telegram/audience  : 발송 대상 수·토큰 설정 여부(토큰 값은 절대 비노출)
# - POST /api/master/vip-cards/telegram/fanout    : 직원(영업자 7명 · TELEGRAM_BOT_TOKEN) +
#        customer_telegram_links 활성 고객(CUSTOMER_TG_BOT_TOKEN)에게 카드 발송
#   · 권한 분리: 비VIP 일반 고객은 1번 카드만(2번 카드 제외) · VIP·직원은 2장 전부
#   · 이미지 URL 은 호출자 입력을 믿지 않고 서버의 VIP_OVERSEAS_TABS 에서 만든다(2번 카드 서명 URL)
#   · asOf 가 오늘(KST)이 아니면 발송하지 않고 409 로 차단
#   · 각 발송의 message_id 를 results 로 반환 → send_alert.py 가 sent_messages.jsonl 에 기록
# ===========================================================================
def _vip_tg_staff_list():
    staff = []
    for sid, ent in EVENTS_STAFF_TG_CHATS.items():
        cid = str((ent or {}).get("chatId") or "").strip()
        if cid:
            staff.append({"staffId": sid, "label": str((ent or {}).get("label") or sid), "chatId": cid})
    raw_env = (os.environ.get("GSI_STAFF_TG_CHATS_JSON") or "").strip()
    if raw_env:
        try:
            extra = json.loads(raw_env)
            if isinstance(extra, dict):
                by_id = {s["staffId"]: s for s in staff}
                for k, v in extra.items():
                    key = re.sub(r"\s+", "", str(k))
                    if isinstance(v, dict):
                        cid = str(v.get("chatId") or v.get("chat_id") or "").strip()
                        lbl = str(v.get("label") or k)
                    else:
                        cid = str(v).strip()
                        lbl = str(k)
                    if key and cid:
                        by_id[key] = {"staffId": key, "label": lbl, "chatId": cid}
                staff = list(by_id.values())
        except Exception:
            pass
    return staff


def _vip_tg_customer_list():
    conn = get_db()
    try:
        rows = conn.execute(
            "SELECT uid, chat_id, tg_username FROM customer_telegram_links WHERE active = 1 ORDER BY uid"
        ).fetchall()
        out = []
        for r in rows:
            lic = _customer_tg_license_info(conn, r["uid"]) or {"active": False, "vip": False, "grade": "일반"}
            out.append({
                "uid": r["uid"], "chatId": str(r["chat_id"] or ""),
                "tgUsername": r["tg_username"] or "",
                "active": bool(lic.get("active")), "vip": bool(lic.get("vip")),
                "grade": lic.get("grade") or "일반",
            })
    finally:
        conn.close()
    return out


def _vip_tg_staff_bot_token():
    return (os.environ.get("TELEGRAM_BOT_TOKEN") or os.environ.get("GSI_TELEGRAM_BOT_TOKEN") or "").strip()


@app.get("/api/master/vip-cards/telegram/audience")
def master_vip_cards_telegram_audience():
    g = _radar_guard()
    if g is not None:
        return g
    staff = _vip_tg_staff_list()
    customers = _vip_tg_customer_list()
    act = [c for c in customers if c.get("active")]
    vip = [c for c in act if c.get("vip")]
    normal = [c for c in act if not c.get("vip")]
    return jsonify(
        ok=True,
        asOf=VIP_OVERSEAS_AS_OF,
        today=datetime.now(KST).strftime("%Y-%m-%d"),
        staffTotal=len(staff),
        staff=[{"staffId": s["staffId"], "label": s["label"]} for s in staff],
        customerLinksActive=len(customers),
        customerActive=len(act),
        customerVip=len(vip),
        customerNormal=len(normal),
        customers=[{"uid": c["uid"], "grade": c["grade"], "active": c["active"], "vip": c["vip"]} for c in customers],
        staffBotConfigured=bool(_vip_tg_staff_bot_token()),
        customerBotConfigured=bool(_customer_tg_token()),
    )


def _vip_tg_api_send(bot_kind, chat_id, kind, photo_url, text):
    token = _vip_tg_staff_bot_token() if bot_kind == "staff" else _customer_tg_token()
    if not token:
        return {"ok": False, "messageId": None, "error": "token_missing"}
    try:
        if kind == "sendPhoto":
            resp = requests.post(
                f"https://api.telegram.org/bot{token}/sendPhoto",
                json={"chat_id": str(chat_id), "photo": photo_url, "caption": text}, timeout=20,
            )
        else:
            resp = requests.post(
                f"https://api.telegram.org/bot{token}/sendMessage",
                json={"chat_id": str(chat_id), "text": text, "disable_web_page_preview": True}, timeout=12,
            )
        try:
            body = resp.json()
        except Exception:
            body = {}
        if resp.status_code == 200 and bool(body.get("ok")):
            mid = (body.get("result") or {}).get("message_id")
            return {"ok": True, "messageId": mid, "error": ""}
        desc = str(body.get("description") or "").strip()[:120]
        return {"ok": False, "messageId": None, "error": f"telegram api error ({resp.status_code})" + (f": {desc}" if desc else "")}
    except Exception as e:
        return {"ok": False, "messageId": None, "error": f"telegram request failed ({type(e).__name__})"}


@app.post("/api/master/vip-cards/telegram/fanout")
def master_vip_cards_telegram_fanout():
    g = _radar_guard()
    if g is not None:
        return g
    data = request.get_json(silent=True) or {}
    today = datetime.now(KST).strftime("%Y-%m-%d")
    as_of = str(data.get("asOf") or VIP_OVERSEAS_AS_OF).strip()
    if as_of != today or VIP_OVERSEAS_AS_OF != today:
        return jsonify(
            ok=False, error="asOf_mismatch",
            message="오늘 날짜 VIP 카드가 아니면 텔레그램 발송을 차단합니다.",
            asOf=as_of, serverAsOf=VIP_OVERSEAS_AS_OF, today=today,
        ), 409
    dry_run = bool(data.get("dryRun"))
    cards_in = data.get("cards") or []
    if not isinstance(cards_in, list) or not cards_in:
        return jsonify(ok=False, error="cards가 필요합니다."), 400
    by_key = {}
    for tab in VIP_OVERSEAS_TABS:
        for p in tab.get("picks") or []:
            by_key[(tab["key"], int(p.get("rank") or 0))] = p
    base = request.host_url.rstrip("/")
    cards = []
    for c in cards_in:
        m = str(c.get("market") or "").strip().lower()
        try:
            rank = int(c.get("rank") or 0)
        except Exception:
            continue
        p = by_key.get((m, rank))
        if not p:
            continue
        kind = str(c.get("kind") or "sendPhoto")
        if kind not in ("sendPhoto", "sendMessage"):
            kind = "sendPhoto"
        caption = str(c.get("caption") or c.get("text") or "").strip()
        if not caption:
            continue
        fn = os.path.basename(str(p.get("image") or ""))
        if rank == 1 or fn in VIP_CARD_PUBLIC_FILES:
            photo = base + "/static_vip_cards/" + fn
        else:
            photo = base + _vip_card_signed_url(fn, entitled=True)
        cards.append({
            "market": m, "rank": rank, "name": p.get("name"), "code": p.get("ticker"),
            "kind": kind, "caption": caption, "photo": photo,
        })
    if not cards:
        return jsonify(ok=False, error="유효한 카드가 없습니다."), 400

    # 2026-12-30: gunicorn 30초 워커 타임아웃으로 순차 42건 발송이 중단된 일이 있어
    #   → 8스레드 병렬 발송 + vip_tg_fanout_log2(날짜·슬롯·채팅·카드 단위) 중복 방지 로그로 바꿨다.
    #   · 슬롯(slot)을 키에 포함 — 같은 날 12:00·15:35 알림이 서로를 건너뛰지 않도록.
    slot = str(data.get("slot") or "manual").strip()[:20] or "manual"
    only_uids = data.get("onlyUids")
    only_set = None
    if isinstance(only_uids, list) and only_uids:
        only_set = {str(x).strip() for x in only_uids if str(x).strip()}
    conn = get_db()
    try:
        conn.execute(
            "CREATE TABLE IF NOT EXISTS vip_tg_fanout_log2 ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "trade_date TEXT NOT NULL, "
            "slot TEXT NOT NULL DEFAULT '', "
            "chat_id TEXT NOT NULL, "
            "uid TEXT NOT NULL DEFAULT '', "
            "tier TEXT NOT NULL DEFAULT '', "
            "market TEXT NOT NULL DEFAULT '', "
            "rank INTEGER NOT NULL DEFAULT 0, "
            "kind TEXT NOT NULL DEFAULT '', "
            "message_id INTEGER, "
            "ok INTEGER NOT NULL DEFAULT 0, "
            "error TEXT NOT NULL DEFAULT '', "
            "created_at TEXT NOT NULL, "
            "UNIQUE(trade_date, slot, chat_id, market, rank, kind))"
        )
        conn.commit()
        done_rows = conn.execute(
            "SELECT chat_id, market, rank, kind FROM vip_tg_fanout_log2 WHERE trade_date = ? AND slot = ? AND ok = 1",
            (today, slot),
        ).fetchall()
    finally:
        conn.close()
    done_keys = {(str(r["chat_id"]), str(r["market"]), int(r["rank"]), str(r["kind"])) for r in done_rows}

    staff = _vip_tg_staff_list()
    customers = [c for c in _vip_tg_customer_list() if c.get("active") and c.get("chatId")]
    plan = []
    for s in staff:
        if only_set is not None and s["staffId"] not in only_set:
            continue
        plan.append({"tier": "staff", "bot": "staff", "uid": s["staffId"], "chatId": s["chatId"], "cards": cards})
    for c in customers:
        if only_set is not None and c["uid"] not in only_set:
            continue
        allowed = cards if c.get("vip") else [x for x in cards if x["rank"] == 1]
        if not allowed:
            continue
        plan.append({"tier": ("vip" if c.get("vip") else "normal"), "bot": "customer", "uid": c["uid"], "chatId": c["chatId"], "cards": allowed})

    jobs = []
    skipped = 0
    for t in plan:
        for x in t["cards"]:
            key = (str(t["chatId"]), str(x["market"]), int(x["rank"]), str(x["kind"]))
            if key in done_keys:
                skipped += 1
                continue
            jobs.append({"tier": t["tier"], "bot": t["bot"], "uid": t["uid"], "chatId": t["chatId"],
                         "kind": x["kind"], "market": x["market"], "rank": x["rank"], "name": x["name"],
                         "photo": x["photo"], "caption": x["caption"]})

    results = []
    if dry_run:
        for j in jobs:
            results.append({"tier": j["tier"], "uid": j["uid"], "chatId": j["chatId"], "kind": j["kind"],
                            "market": j["market"], "rank": j["rank"], "name": j["name"], "photo": j["photo"],
                            "ok": None, "messageId": None, "error": "", "dryRun": True})
    elif jobs:
        def _run(j):
            r = _vip_tg_api_send(j["bot"], j["chatId"], j["kind"], j["photo"], j["caption"])
            return {"tier": j["tier"], "uid": j["uid"], "chatId": j["chatId"], "kind": j["kind"],
                    "market": j["market"], "rank": j["rank"], "name": j["name"], "photo": j["photo"], **r}
        with ThreadPoolExecutor(max_workers=8) as ex:
            results = list(ex.map(_run, jobs))
        conn = get_db()
        try:
            now_iso = datetime.now(KST).isoformat(timespec="seconds")
            for r in results:
                try:
                    conn.execute(
                        "INSERT INTO vip_tg_fanout_log2 (trade_date, slot, chat_id, uid, tier, market, rank, kind, message_id, ok, error, created_at) "
                        "VALUES (?,?,?,?,?,?,?,?,?,?,?,?) "
                        "ON CONFLICT(trade_date, slot, chat_id, market, rank, kind) DO UPDATE SET message_id=excluded.message_id, "
                        "ok=excluded.ok, error=excluded.error, created_at=excluded.created_at, tier=excluded.tier, uid=excluded.uid",
                        (today, slot, str(r["chatId"]), r["uid"], r["tier"], r["market"], int(r["rank"]), r["kind"],
                         r.get("messageId"), 1 if r.get("ok") else 0, r.get("error") or "", now_iso),
                    )
                except Exception:
                    pass
            conn.commit()
        finally:
            conn.close()
    sent = sum(1 for r in results if r.get("ok") is True)
    failed = sum(1 for r in results if r.get("ok") is False)
    return jsonify(
        ok=bool(dry_run or failed == 0),
        dryRun=dry_run,
        asOf=as_of,
        staffCount=len(staff),
        customerActive=len(customers),
        customerVip=sum(1 for c in customers if c.get("vip")),
        customerNormal=sum(1 for c in customers if not c.get("vip")),
        targets=len(plan),
        skippedAlreadySent=skipped,
        totalMessages=len(results),
        sent=sent,
        failed=failed,
        staffBotConfigured=bool(_vip_tg_staff_bot_token()),
        customerBotConfigured=bool(_customer_tg_token()),
        results=results,
    )

# ===========================================================================
# 마스터 전용 · 기억할 가격 자동 성적표 (vip_card_scorecard DB + API) (2026-12-28)
# - GET /api/master/vip-overseas/scorecard?market=kr|coin  (첫 줄 _radar_guard() -> 비인증·직원·고객 401)
# - 카드에 적은 기준가 · 오를 때 막힐 자리(resist) · 내릴 때 버텨야 할 자리(support)를
#   vip_card_scorecard 테이블에 저장(초기 4장 실측 시드 · UNIQUE(trade_date, market, symbol_code))하고
#   실시간 현재가(국내주식 Yahoo Finance · 코인 업비트 · 30초 캐시)와 자동 대조한다.
# - 신규 테이블 vip_card_scorecard 만 lazy 생성 · 기존 radar_scorecard(is_demo=0)·이벤트 테이블 무접촉
# ===========================================================================
VIP_SCORECARD_TTL = 30
VIP_SCORECARD_CACHE = {}
VIP_SCORECARD_CACHE_LOCK = threading.Lock()
VIP_SCORECARD_TABLE_SQL = (
    "CREATE TABLE IF NOT EXISTS vip_card_scorecard ("
    "id INTEGER PRIMARY KEY AUTOINCREMENT, "
    "trade_date TEXT NOT NULL, "
    "market TEXT NOT NULL, "
    "rank INTEGER NOT NULL DEFAULT 1, "
    "symbol_code TEXT NOT NULL, "
    "symbol_name TEXT NOT NULL, "
    "currency TEXT NOT NULL DEFAULT 'KRW', "
    "base_price REAL NOT NULL, "
    "resist_low REAL NOT NULL, "
    "resist_high REAL NOT NULL, "
    "support_low REAL NOT NULL, "
    "support_high REAL NOT NULL, "
    "fx_rate REAL NOT NULL DEFAULT 0, "
    "base_label TEXT NOT NULL DEFAULT '', "
    "resist_label TEXT NOT NULL DEFAULT '', "
    "support_label TEXT NOT NULL DEFAULT '', "
    "created_at_kst TEXT NOT NULL, "
    "UNIQUE(trade_date, market, symbol_code))"
)
# 2026-12-28 시각 카드 4장의 '기억할 가격' 실측값 시드 (중복은 UNIQUE + INSERT OR IGNORE 로 차단)
VIP_SCORECARD_SEED = [
    ("2026-12-28", "kr", 1, "105560", "KB금융", "KRW", 143500.0, 146000.0, 151000.0, 140000.0, 142600.0, 0.0,
     "143,500원", "146,000~151,000원", "140,000~142,600원"),
    ("2026-12-28", "kr", 2, "012450", "한화에어로스페이스", "KRW", 735000.0, 750000.0, 765000.0, 700000.0, 700000.0, 0.0,
     "735,000원", "750,000~765,000원", "700,000원 부근"),
    ("2026-12-28", "coin", 1, "BTC", "비트코인", "USD", 47745.0, 50000.0, 50662.0, 46443.0, 46443.0, 1332.8,
     "$47,745 (약 6,363만원)", "$50,000~50,662 (약 6,664~6,752만원)", "$46,443 (약 6,190만원)"),
    ("2026-12-28", "coin", 2, "ETH", "이더리움", "USD", 1529.0, 1656.0, 1691.0, 1304.0, 1381.0, 1332.8,
     "$1,529 (약 204만원)", "$1,656~1,691 (약 221~225만원)", "$1,304~1,381 (약 174~184만원)"),
    # 2026-12-29 쿠바 이슈 반영 4장 (삼성SDI·한화시스템 / 돌핀·메타다오) — 코인은 업비트 KRW 원화 가격
    ("2026-12-29", "kr", 1, "006400", "삼성SDI", "KRW", 452000.0, 455000.0, 461000.0, 420000.0, 421000.0, 0.0,
     "452,000원", "455,000~461,000원 (10일선 455,500 · 20일선 461,000)", "420,000~421,000원 (전일 종가 420,500 · 오늘 저가)"),
    ("2026-12-29", "kr", 2, "272210", "한화시스템", "KRW", 76800.0, 79500.0, 80400.0, 70100.0, 72400.0, 0.0,
     "76,800원", "79,500~80,400원 (10/1 · 10/12 고점)", "70,100~72,400원 (전일 종가 70,100 · 5일선 72,400)"),
    ("2026-12-29", "coin", 1, "POD", "돌핀", "KRW", 564.0, 600.0, 607.0, 480.0, 483.0, 0.0,
     "564원", "600~607원 (오늘 고가 607 · 넘으면 658원)", "480~483원 (오늘 저가 480 · 시가 483)"),
    ("2026-12-29", "coin", 2, "META2", "메타다오", "KRW", 3684.0, 3775.0, 3775.0, 3396.0, 3396.0, 0.0,
     "3,684원", "3,775원 (오늘 고가 · 넘으면 4,033원)", "3,396원 (오늘 시가·저가 · 무너지면 3,001원)"),
    # 2026-12-30 새 4장 (삼성바이오로직스·LG에너지솔루션 / NEAR·STRK) — 코인은 바이낸스 글로벌 USD 기준(fx 1,349.25 업비트 BTC 교차)
    ("2026-12-30", "kr", 1, "207940", "삼성바이오로직스", "KRW", 1530000.0, 1560000.0, 1578000.0, 1480000.0, 1481000.0, 0.0,
     "1,530,000원", "1,560,000~1,578,000원 (11/5~11/9 고점 · 넘으면 1,600,000원)", "1,480,000~1,481,000원 (오늘 저가 1,480,000 · 시가 1,481,000)"),
    ("2026-12-30", "kr", 2, "373220", "LG에너지솔루션", "KRW", 367000.0, 374000.0, 376000.0, 351500.0, 354500.0, 0.0,
     "367,000원", "374,000~376,000원 (9/4~9/16 고점 · 넘으면 386,500~395,000원)", "351,500~354,500원 (오늘 저가 351,500 · 전일 종가 354,500)"),
    ("2026-12-30", "coin", 1, "NEAR", "니어프로토콜", "USD", 2.315, 2.40, 2.46, 2.27, 2.31, 1349.25,
     "$2.32 (약 3,124원)", "$2.40~2.46 (약 3,238~3,319원) (12/15~19 고점대 · 넘으면 $2.55)", "$2.27~2.31 (약 3,063~3,117원) (오늘 저가·시가 $2.281 · 20일선 $2.309)"),
    ("2026-12-30", "coin", 2, "STRK", "스타크넷", "USD", 0.05992, 0.0615, 0.0639, 0.0580, 0.0587, 1349.25,
     "$0.0599 (약 81원)", "$0.0615~0.0639 (약 83~86원) (12/29 고점 $0.06146 · 12/26 고점 $0.06387)", "$0.0580~0.0587 (약 78~79원) (오늘 저가 $0.05838 · 시가 $0.05868)"),
]


def _vip_scorecard_seed(conn):
    now = _radar_kst_str()
    for r in VIP_SCORECARD_SEED:
        conn.execute(
            "INSERT OR IGNORE INTO vip_card_scorecard "
            "(trade_date, market, rank, symbol_code, symbol_name, currency, base_price, resist_low, resist_high, "
            "support_low, support_high, fx_rate, base_label, resist_label, support_label, created_at_kst) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12], r[13], r[14], now),
        )
    conn.commit()


def _vip_scorecard_conn():
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute(VIP_SCORECARD_TABLE_SQL)
    _vip_scorecard_seed(conn)
    return conn


def _vip_naver_live_stats(codes):
    """네이버 금융 실시간 일간 등락률(%) + 시가 — 캡션 '현재가 (+X.XX%)' · 시가 대비용. 실패 시 빈 dict."""
    out = {}
    cs = [str(c) for c in (codes or []) if re.match(r"^[0-9A-Za-z]{6}$", str(c or ""))]
    if not cs:
        return out
    try:
        r = requests.get(
            "https://polling.finance.naver.com/api/realtime/domestic/stock/" + ",".join(cs),
            headers={
                "User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
                "Referer": "https://m.stock.naver.com/",
                "Accept": "application/json",
            },
            timeout=(2.5, 5.0),
        )
        r.raise_for_status()
        for d in r.json().get("datas") or []:
            c = str(d.get("itemCode") or "")
            pct = _radar_num(d.get("fluctuationsRatioRaw"))
            op = _radar_num(d.get("openPriceRaw"))
            cur_n = _radar_num(d.get("closePriceRaw"))
            hi_n = _radar_num(d.get("highPriceRaw"))
            lo_n = _radar_num(d.get("lowPriceRaw"))
            if c:
                out[c] = {
                    "dayChangePct": (round(float(pct), 2) if pct is not None else None),
                    "openKrw": op, "currentKrw": cur_n, "highKrw": hi_n, "lowKrw": lo_n,
                }
    except Exception as e:
        app.logger.warning("vip naver live stats failed: %s", str(e)[:160])
    return out


def _vip_scorecard_fetch_kr(codes):
    """국내주식 실시간 현재가 + 최근 1달 일봉 (Yahoo Finance) + 일간 등락률(네이버 금융). codes -> {code: quote(KRW)}."""
    out = {}
    hdr = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
    live_stats = _vip_naver_live_stats(codes)
    for code in codes:
        if not re.match(r"^[0-9A-Za-z]{6}$", str(code or "")):
            continue
        for suf in (".KS", ".KQ"):
            sym = str(code) + suf
            try:
                r = requests.get(
                    "https://query1.finance.yahoo.com/v8/finance/chart/" + sym,
                    params={"interval": "1d", "range": "1mo", "includePrePost": "false"},
                    headers=hdr, timeout=(2.5, 7.0),
                )
                r.raise_for_status()
                res = ((r.json() or {}).get("chart") or {}).get("result") or []
                if not res:
                    continue
                meta = res[0].get("meta") or {}
                cur = _radar_num(meta.get("regularMarketPrice"))
                if not cur or cur <= 0:
                    continue
                qlist = (res[0].get("indicators") or {}).get("quote") or [{}]
                q = qlist[0] if qlist else {}
                highs = q.get("high") or []
                lows = q.get("low") or []
                closes = q.get("close") or []
                bars = {}
                for i, t in enumerate(res[0].get("timestamp") or []):
                    try:
                        dstr = datetime.fromtimestamp(t, KST).strftime("%Y-%m-%d")
                    except Exception:
                        continue
                    hi = _radar_num(highs[i]) if i < len(highs) else None
                    lo = _radar_num(lows[i]) if i < len(lows) else None
                    cl = _radar_num(closes[i]) if i < len(closes) else None
                    if hi is None and lo is None and cl is None:
                        continue
                    prev = bars.get(dstr) or {}
                    h_cands = [x for x in (prev.get("high"), hi) if x is not None]
                    l_cands = [x for x in (prev.get("low"), lo) if x is not None]
                    bars[dstr] = {
                        "high": max(h_cands) if h_cands else None,
                        "low": min(l_cands) if l_cands else None,
                        "close": cl if cl is not None else prev.get("close"),
                    }
                rt = _radar_num(meta.get("regularMarketTime"))
                qdt = datetime.fromtimestamp(rt, KST) if rt else datetime.now(KST)
                ns = live_stats.get(str(code)) or {}
                out[str(code)] = {
                    "currentKrw": (ns.get("currentKrw") or cur),
                    "dayHighKrw": (ns.get("highKrw") or _radar_num(meta.get("regularMarketDayHigh"))),
                    "dayLowKrw": (ns.get("lowKrw") or _radar_num(meta.get("regularMarketDayLow"))),
                    "barsKrw": bars,
                    "quotedAtKst": qdt.strftime("%Y-%m-%d %H:%M:%S KST"),
                    "dayChangePct": ns.get("dayChangePct"),
                    "openKrw": ns.get("openKrw"),
                    "source": "Yahoo Finance",
                    "symbol": sym,
                }
                break
            except Exception:
                continue
    return out


def _vip_scorecard_fetch_coin(codes):
    """코인 실시간 현재가 + 일봉(09:00 KST 기준) (업비트 공개 API). codes -> {code: quote(KRW)}."""
    out = {}
    hdr = {"User-Agent": "Mozilla/5.0 (GSI ProDesk master scorecard)", "Accept": "application/json"}
    markets = ["KRW-" + str(c) for c in codes]
    if not markets:
        return out
    tick = {}
    try:
        r = requests.get(
            "https://api.upbit.com/v1/ticker?markets=" + ",".join(markets),
            headers=hdr, timeout=(2.5, 6.0),
        )
        r.raise_for_status()
        for t in r.json() or []:
            m = str(t.get("market") or "")
            code = m.split("-", 1)[-1]
            cur = _radar_num(t.get("trade_price"))
            if not code or not cur or cur <= 0:
                continue
            tms = _radar_num(t.get("trade_timestamp"))
            qdt = datetime.fromtimestamp(tms / 1000.0, KST) if tms else datetime.now(KST)
            tick[code] = {
                "currentKrw": cur,
                "dayHighKrw": _radar_num(t.get("high_price")),
                "dayLowKrw": _radar_num(t.get("low_price")),
                "dayChangePct": round(float(_radar_num(t.get("signed_change_rate")) or 0.0) * 100.0, 2),
                "openKrw": _radar_num(t.get("opening_price")),
                "quotedAtKst": qdt.strftime("%Y-%m-%d %H:%M:%S KST"),
            }
    except Exception as e:
        app.logger.warning("vip scorecard upbit ticker failed: %s", str(e)[:160])
    for code in codes:
        code = str(code)
        if code not in tick:
            continue
        bars = {}
        try:
            r = requests.get(
                "https://api.upbit.com/v1/candles/days",
                params={"market": "KRW-" + code, "count": 30},
                headers=hdr, timeout=(2.5, 6.0),
            )
            r.raise_for_status()
            for c in r.json() or []:
                dstr = str(c.get("candle_date_time_kst") or "")[:10]
                hi = _radar_num(c.get("high_price"))
                lo = _radar_num(c.get("low_price"))
                cl = _radar_num(c.get("trade_price"))
                if not dstr or hi is None or lo is None:
                    continue
                bars[dstr] = {"high": hi, "low": lo, "close": cl}
        except Exception as e:
            app.logger.warning("vip scorecard upbit candles %s failed: %s", code, str(e)[:160])
        out[code] = dict(tick[code], barsKrw=bars, source="업비트 (Upbit)", symbol="KRW-" + code)
    return out


def _vip_scorecard_quotes(market, codes):
    """30초 캐시 · 시장별 실시간 시세 일괄 조회. 실패해도 예외 없이 빈 dict."""
    codes = sorted({str(c) for c in (codes or []) if c})
    if not codes:
        return {}
    key = market + ":" + ",".join(codes)
    with VIP_SCORECARD_CACHE_LOCK:
        node = VIP_SCORECARD_CACHE.get(key)
    if node and (time.time() - node["ts"] < VIP_SCORECARD_TTL):
        return copy.deepcopy(node["map"])
    raw = {}
    try:
        raw = _vip_scorecard_fetch_kr(codes) if market == "kr" else _vip_scorecard_fetch_coin(codes)
    except Exception as e:
        app.logger.warning("vip scorecard quote fetch %s failed: %s", market, str(e)[:200])
        raw = {}
    if raw:
        with VIP_SCORECARD_CACHE_LOCK:
            VIP_SCORECARD_CACHE[key] = {"ts": time.time(), "map": copy.deepcopy(raw)}
    return raw


def _vsc_signed_pct(v, digits=1):
    try:
        f = float(v)
    except Exception:
        return "-"
    return (("+" if f >= 0 else "") + ("%." + str(int(digits)) + "f%%")) % f


def _vsc_fmt_krw(v):
    return f"{int(round(float(v))):,}원"


def _vsc_fmt_coin(usd, fx):
    """코인 가격 달러(원화) 병기 표기 — $100 이상은 정수, $1~100은 소수 2~3자리, $1 미만은 소수 4자리."""
    try:
        usd = float(usd)
    except Exception:
        return "-"
    if usd >= 100:
        usd_txt = f"${int(round(usd)):,}"
    elif usd >= 1:
        usd_txt = "$" + f"{usd:,.3f}".rstrip("0").rstrip(".")
    else:
        usd_txt = "$" + f"{usd:.4f}"
    if fx and fx > 0:
        krw = usd * float(fx)
        if krw >= 100000000:
            return usd_txt + " (약 " + f"{krw / 100000000.0:,.2f}" + "억원)"
        if krw >= 10000:
            return usd_txt + " (약 " + f"{int(round(krw / 10000.0)):,}" + "만원)"
        if krw >= 100:
            return usd_txt + " (약 " + f"{int(round(krw)):,}" + "원)"
        return usd_txt + " (약 " + f"{krw:.1f}" + "원)"
    return usd_txt


def _vip_scorecard_build_item(row, quote):
    """DB 1행 + 실시간 시세 -> 기준가 대비 현재%·장중 최고 도달%·막힐 자리 도달/버팀 자리 유지 판정."""
    market = row["market"]
    code = str(row["symbol_code"])
    is_coin = (row["currency"] == "USD")
    fx = _radar_num(row["fx_rate"])
    if is_coin and (not fx or fx <= 0):
        fx = VIP_OVERSEAS_FX_KRW

    def conv(v):
        if v is None:
            return None
        v = float(v)
        return (v / fx) if is_coin else v

    def disp(v):
        if v is None:
            return "-"
        return _vsc_fmt_coin(v, fx) if is_coin else _vsc_fmt_krw(v)

    base = float(row["base_price"])
    resist_low = float(row["resist_low"])
    resist_high = float(row["resist_high"])
    support_low = float(row["support_low"])
    support_high = float(row["support_high"])
    trade_date = str(row["trade_date"])
    default_src = "Yahoo Finance" if market == "kr" else "업비트 (Upbit)"
    live = bool(quote and quote.get("currentKrw"))
    if live:
        cur_raw = float(quote["currentKrw"])
        highs = []
        lows = []
        for d, b in (quote.get("barsKrw") or {}).items():
            if str(d) < trade_date:
                continue
            if b.get("high") is not None:
                highs.append(float(b["high"]))
            if b.get("low") is not None:
                lows.append(float(b["low"]))
        today_kst = datetime.now(KST).strftime("%Y-%m-%d")
        if today_kst >= trade_date and (market == "kr" or not highs):
            if quote.get("dayHighKrw") is not None:
                highs.append(float(quote["dayHighKrw"]))
            if quote.get("dayLowKrw") is not None:
                lows.append(float(quote["dayLowKrw"]))
        high_raw = max(highs) if highs else cur_raw
        low_raw = min(lows) if lows else cur_raw
        cur = conv(cur_raw)
        high = max(conv(high_raw), cur)
        low = min(conv(low_raw), cur)
        src = quote.get("source") or default_src
        quoted_at = quote.get("quotedAtKst") or ""
        live_symbol = quote.get("symbol") or code
    else:
        cur = high = low = base
        src = default_src
        quoted_at = ""
        live_symbol = code

    cur_pct = round((cur - base) / base * 100.0, 2) if base else 0.0
    day_pct_raw = quote.get("dayChangePct") if live else None
    day_pct = round(float(day_pct_raw), 2) if day_pct_raw is not None else cur_pct
    day_dir = "up" if day_pct > 0 else ("down" if day_pct < 0 else "flat")
    high_pct = round((high - base) / base * 100.0, 2) if base else 0.0
    resist_reached = bool(live and high >= resist_low - 1e-6)
    support_held = bool(live and low >= support_low - 1e-6)
    # 목표가 터치 · 청산 완료 — 당일 고가가 '막힐 자리' 하단 이상을 1회라도 터치
    target_touched = resist_reached
    open_raw = quote.get("openKrw") if live else None
    open_px = float(open_raw) if (open_raw is not None and float(open_raw) > 0) else 0.0
    if live and open_px > 0:
        open_pct = round((cur - open_px) / open_px * 100.0, 2)
        max_open_pct = round((high - open_px) / open_px * 100.0, 2)
    else:
        open_pct = 0.0
        max_open_pct = 0.0
    target_status = ""
    if target_touched:
        # 2026-12-30 캡틴 지시: 목표가 터치 괄호 퍼센트는 시가 대비(max_open_pct)가 아니라 포착가(base) 기준(highPct)
        target_status = "✅ 목표가 터치 · 청산 완료 (%+.2f%%)" % high_pct
    if not live:
        resist_status = "확인 중"
        support_status = "확인 중"
        resist_note = "실시간 시세 확인 중"
        support_note = "실시간 시세 확인 중"
    else:
        resist_status = "도달 ✓" if resist_reached else "진행중"
        support_status = "유지 ✓" if support_held else "이탈 주의"
        if resist_reached:
            resist_note = "고가 " + disp(high)
        else:
            gap = ((resist_low - cur) / cur * 100.0) if cur else 0.0
            resist_note = "도달까지 " + _vsc_signed_pct(gap, 1)
        if support_held:
            support_note = "저가 " + disp(low)
        else:
            gap = ((support_low - low) / support_low * 100.0) if support_low else 0.0
            support_note = "방어선 아래 -" + ("%.1f" % gap) + "%"

    return {
        "id": row["id"],
        "tradeDate": trade_date,
        "market": market,
        "rank": int(row["rank"] or 1),
        "symbolCode": code,
        "symbolName": row["symbol_name"],
        "currency": row["currency"],
        "live": live,
        "liveSymbol": live_symbol,
        "quoteSource": src,
        "quotedAtKst": quoted_at,
        "basePrice": round(base, 2),
        "baseLabel": row["base_label"] or disp(base),
        "resistLow": round(resist_low, 2),
        "resistHigh": round(resist_high, 2),
        "resistLabel": row["resist_label"] or disp(resist_low),
        "supportLow": round(support_low, 2),
        "supportHigh": round(support_high, 2),
        "supportLabel": row["support_label"] or disp(support_low),
        "currentPrice": round(cur, 2),
        "currentLabel": disp(cur),
        "currentPct": cur_pct,
        "currentPctText": _vsc_signed_pct(cur_pct, 1),
        "dayChangePct": day_pct,
        "dayChangePctText": (("+" if day_pct > 0 else "") + ("%.2f%%" % day_pct)),
        "dayChangeDir": day_dir,
        "openPrice": round(open_px, 2) if open_px > 0 else None,
        "openLabel": disp(open_px) if open_px > 0 else "-",
        "openChangePct": open_pct,
        "openChangePctText": _vsc_signed_pct(open_pct, 2),
        "maxOpenPct": max_open_pct,
        "maxOpenPctText": _vsc_signed_pct(max_open_pct, 2),
        "targetTouched": bool(target_touched),
        "targetStatus": target_status,
        "highPrice": round(high, 2),
        "highLabel": disp(high),
        "highPct": high_pct,
        "highPctText": _vsc_signed_pct(high_pct, 1),
        "lowPrice": round(low, 2),
        "lowLabel": disp(low),
        "resistReached": resist_reached,
        "resistStatus": resist_status,
        "resistNote": resist_note,
        "supportHeld": support_held,
        "supportStatus": support_status,
        "supportNote": support_note,
    }


def _vip_scorecard_build_response(market, full=True):
    """vip_card_scorecard DB + 실시간 시세 -> 성적표 응답 payload.
    full=False(일반·거래회원): 1번만 수치 반환, 2번 이하는 {"rank":N,"locked":true} 만 남기고 전부 제거.
    """
    conn = _vip_scorecard_conn()
    try:
        rows = conn.execute(
            "SELECT * FROM vip_card_scorecard WHERE market=? AND trade_date="
            "(SELECT MAX(trade_date) FROM vip_card_scorecard WHERE market=?) ORDER BY rank ASC, id ASC",
            (market, market),
        ).fetchall()
    finally:
        conn.close()
    codes = [str(r["symbol_code"]) for r in rows]
    quotes = _vip_scorecard_quotes(market, codes) if codes else {}
    full_items = [_vip_scorecard_build_item(r, quotes.get(str(r["symbol_code"]))) for r in rows]
    locked_count = 0
    if full:
        items = full_items
    else:
        items = []
        for it in full_items:
            if int(it.get("rank") or 0) == 1:
                items.append(it)
            else:
                items.append({"rank": int(it.get("rank") or 0), "locked": True})
                locked_count += 1
    metric_items = [it for it in items if "highPct" in it and "currentPct" in it]
    n = len(metric_items)
    live_n = sum(1 for it in metric_items if it.get("live"))
    high_vals = [it["highPct"] for it in metric_items]
    cur_vals = [it["currentPct"] for it in metric_items]
    avg_high = (sum(high_vals) / n) if n else 0.0
    avg_cur = (sum(cur_vals) / n) if n else 0.0
    reached_n = sum(1 for it in metric_items if it.get("resistReached"))
    held_n = sum(1 for it in metric_items if it.get("supportHeld"))
    headline = "총 %d건 · 평균 최고 %s · 막힐 자리 도달 %d건 · 방어선 유지 %d/%d" % (
        n, _vsc_signed_pct(avg_high, 1), reached_n, held_n, n,
    )
    return {
        "market": market,
        "marketLabel": "국내주식" if market == "kr" else "코인",
        "asOf": VIP_OVERSEAS_AS_OF,
        "fxRate": VIP_OVERSEAS_FX_KRW,
        "cacheSeconds": VIP_SCORECARD_TTL,
        "liveAvailable": bool(live_n),
        "liveCount": live_n,
        "lockedCount": locked_count,
        "quoteSource": "Yahoo Finance" if market == "kr" else "업비트 (Upbit)",
        "generatedAtKst": _radar_kst_str(),
        "summary": {
            "total": n,
            "avgHighPct": round(avg_high, 2),
            "avgHighPctText": _vsc_signed_pct(avg_high, 1),
            "avgCurrentPct": round(avg_cur, 2),
            "avgCurrentPctText": _vsc_signed_pct(avg_cur, 1),
            "resistReachedCount": reached_n,
            "supportHeldCount": held_n,
            "headline": headline,
        },
        "items": items,
    }


@app.get("/api/master/vip-overseas/scorecard")
def api_master_vip_overseas_scorecard():
    """마스터 전용 · 기억할 가격 자동 성적표 (X-Master-Pin 필수 · 무인증/직원/고객 401)."""
    g = _radar_guard()
    if g is not None:
        return g
    market = (request.args.get("market") or "").strip().lower()
    if market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    return jsonify(ok=True, **_vip_scorecard_build_response(market, full=True))


@app.get("/api/vip-cards/scorecard")
def api_vip_cards_scorecard():
    """전 회원 · 기억할 가격 자동 성적표 (마스터·직원·활성 고객 · 무인증/미리보기 401).
    일반·거래회원(Lv.1·Lv.2) 응답은 1번 종목만 수치 반환, 2번 이하는 locked:true 플레이스홀더만.
    """
    auth, denied = _radar_read_guard()
    if denied:
        return denied
    market = (request.args.get("market") or "").strip().lower()
    if market not in ("kr", "coin"):
        return jsonify(ok=False, error="market은 kr 또는 coin이어야 합니다."), 400
    viewer = _vip_cards_viewer(auth)
    payload = _vip_scorecard_build_response(market, full=viewer["full"])
    return jsonify(ok=True, viewer=viewer, **payload)


if not os.environ.get("GSI_DISABLE_WATCHER"):
    threading.Thread(target=_push_watcher_loop, daemon=True).start()


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port)
