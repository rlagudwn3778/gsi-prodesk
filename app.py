import base64
import json
import os
import random
import re
import sqlite3
import string
import threading
import time
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from urllib.parse import quote, unquote
from flask import Flask, jsonify, request, send_from_directory
import requests

app = Flask(__name__, static_folder=".")

DB_PATH = os.environ.get("GSI_DB_PATH") or ("/var/data/gsi_licenses.db" if os.path.isdir("/var/data") else "/tmp/gsi_licenses.db")
MASTER_PIN = os.environ.get("GSI_MASTER_PIN", "51225875")
KST = timezone(timedelta(hours=9))

SYMBOL_MAP = {
    "US100": "NQ=F",
    "XAUUSD": "GC=F",
    "US30": "YM=F",
    "WTI": "CL=F",
    "BTCUSD": "BTC-USD",
    "EURUSD": "EURUSD=X",
}

MTR_CANDLE_CACHE = {}
MTR_QUOTE_CACHE = {}

MTR_INTERVAL_MAP = {
    "1m": ("M1", 86400 * 1000),
    "5m": ("M5", 86400 * 1000 * 3),
    "15m": ("M15", 86400 * 1000 * 7),
    "60m": ("H1", 86400 * 1000 * 20),
}

INTERVAL_MAP = {
    "1m": ("1m", "5d"),
    "5m": ("5m", "5d"),
    "15m": ("15m", "1mo"),
    "60m": ("60m", "1mo"),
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
            updated_at TEXT NOT NULL
        )
        """
    )
    cols = [r[1] for r in conn.execute("PRAGMA table_info(licenses)").fetchall()]
    if "created_by" not in cols:
        conn.execute("ALTER TABLE licenses ADD COLUMN created_by TEXT NOT NULL DEFAULT 'MASTER'")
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
            created_at TEXT NOT NULL
        )
        """
    )
    conn.commit()
    return conn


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


def row_to_dict(row):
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
    return {
        "uid": row["uid"],
        "staffName": row["staff_name"],
        "kakao": row["kakao"],
        "tg": row["tg"],
        "preset": row["preset"],
        "customInd": custom_ind,
        "goalLots": row["goal_lots"],
        "curLots": row["cur_lots"],
        "expiresAt": exp.strftime("%Y-%m-%d %H:%M"),
        "remHours": max(0, rem_sec // 3600),
        "locked": locked,
        "expired": expired,
        "active": active,
        "reason": reason,
        "createdBy": row["created_by"] if "created_by" in row.keys() else "MASTER",
    }


@app.get("/")
def home():
    resp = send_from_directory(".", "index.html")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


@app.get("/apply")
def apply_page():
    resp = send_from_directory(".", "apply.html")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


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
    source = (data.get("source") or "").strip()[:60]
    website = data.get("website")
    raw_elapsed = data.get("elapsedMs")
    try:
        elapsed_ms = float(raw_elapsed)
    except (TypeError, ValueError):
        elapsed_ms = 0

    # 1) 봇/매크로 방어: 허니팟 입력 또는 3초 미만 초고속 제출
    if (website is not None and str(website).strip() != "") or elapsed_ms < 3000:
        return jsonify(ok=False, error="비정상적인 접근이 감지되었습니다. 잠시 후 다시 시도해 주세요."), 400

    if not seed or not experience or not symbols or not name or not phone or not agreed:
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

    log_activity("APPLY", "신규 신청", "3일 체험 신청", f"{name} · {seed} · {sym_str}")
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


@app.get("/manifest.webmanifest")
def manifest_file():
    resp = send_from_directory(".", "manifest.webmanifest", mimetype="application/manifest+json")
    resp.headers["Cache-Control"] = "public, max-age=86400"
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
    conn = get_db()
    if auth["role"] == "master":
        rows = conn.execute("SELECT * FROM licenses ORDER BY updated_at DESC").fetchall()
    else:
        rows = conn.execute(
            "SELECT * FROM licenses WHERE created_by = ? ORDER BY updated_at DESC",
            (auth["staffId"],),
        ).fetchall()
    conn.close()
    return jsonify(ok=True, items=[row_to_dict(r) for r in rows])


@app.post("/api/admin/save")
def admin_save():
    data = request.get_json(silent=True) or {}
    auth = verify_staff_or_master(data.get("staffId", ""), data.get("passcode", ""))
    if not auth:
        return jsonify(ok=False, error="직원 인증이 만료되었거나 차단되었습니다."), 401
    uid = (data.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="고객 코드(ID)를 입력해 주세요."), 400

    days = float(data.get("days", 3))
    now = datetime.now(KST)
    expires_at = (now + timedelta(days=days)).isoformat()
    conn = get_db()
    conn.execute(
        """
        INSERT INTO licenses (uid, staff_name, kakao, tg, preset, custom_ind, goal_lots, cur_lots, expires_at, locked, created_by, updated_at)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, ?)
        ON CONFLICT(uid) DO UPDATE SET
            staff_name=excluded.staff_name,
            kakao=excluded.kakao,
            tg=excluded.tg,
            preset=excluded.preset,
            goal_lots=excluded.goal_lots,
            cur_lots=excluded.cur_lots,
            expires_at=excluded.expires_at,
            locked=0,
            updated_at=excluded.updated_at
        """,
        (
            uid,
            (data.get("staffName") or "GSI 전담팀").strip(),
            (data.get("kakao") or "http://pf.kakao.com/_xoxoxaun/chat").strip(),
            (data.get("tg") or "https://t.me/+TzzgYoKCO7I0YmFl").strip(),
            (data.get("preset") or "alphaview").strip(),
            "{}",
            float(data.get("goalLots", 100)),
            float(data.get("curLots", 0)),
            expires_at,
            auth["staffId"],
            now.isoformat(),
        ),
    )
    conn.commit()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    log_activity(auth["staffId"], auth["staffName"], "고객 발급", f"{uid} ({int(days)}일)")
    return jsonify(ok=True, item=row_to_dict(row))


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
    if action == "lock":
        conn.execute("UPDATE licenses SET locked = 1, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action == "unlock":
        conn.execute("UPDATE licenses SET locked = 0, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action in ("extend3", "extend7", "extend30"):
        add_d = 3 if action == "extend3" else (7 if action == "extend7" else 30)
        new_exp = (now + timedelta(days=add_d)).isoformat()
        conn.execute("UPDATE licenses SET locked = 0, expires_at = ?, updated_at = ? WHERE uid = ?", (new_exp, now.isoformat(), uid))
    elif action == "set_lots":
        cur_lots = max(0.0, float(data.get("curLots", 0) or 0))
        conn.execute("UPDATE licenses SET cur_lots = ?, updated_at = ? WHERE uid = ?", (cur_lots, now.isoformat(), uid))
        conn.commit()
        conn.close()
        log_activity(auth["staffId"], auth["staffName"], "랏수 수정", f"{uid} → {cur_lots:.1f} Lot")
        return jsonify(ok=True, curLots=cur_lots)
    conn.commit()
    conn.close()
    log_activity(auth["staffId"], auth["staffName"], "상태 변경", f"{uid} → {action}")
    return jsonify(ok=True)


NEWS_QUERY_MAP = {
    "ALL": "나스닥 금값 비트코인 증시",
    "US100": "나스닥 선물 연준",
    "XAUUSD": "국제 금값 시세",
    "US30": "다우존스 미국 증시",
    "WTI": "국제유가 WTI",
    "BTCUSD": "비트코인 시세",
    "EURUSD": "유로 달러 환율",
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
    yf_sym = SYMBOL_MAP.get(sym, "NQ=F")
    interval, rng = INTERVAL_MAP.get(tf, ("5m", "1d"))
    dec = 5 if sym == "EURUSD" else 2

    def fetch_mtr():
        token = os.environ.get("MTR_TRADER_API_TOKEN", "").strip()
        if not token:
            return None
        mtr_tf, span_ms = MTR_INTERVAL_MAP.get(tf, ("M5", 86400 * 1000 * 3))
        headers = {"Authorization": f"Bearer {token}"}
        now_ts = datetime.now(timezone.utc).timestamp()
        ckey = f"{sym}:{tf}"
        cached_c = MTR_CANDLE_CACHE.get(ckey)
        if cached_c and (now_ts - cached_c["ts"] < 30):
            candles = cached_c["candles"]
        else:
            now_ms = int(now_ts * 1000)
            all_c = []
            chunk_to = now_ms
            step_ms = span_ms // 2
            for idx in range(5):
                if idx > 0:
                    time.sleep(0.15)
                chunk_from = chunk_to - step_ms
                r = requests.get(
                    f"https://trader-api.match-trader.com/v1/candles?symbol={sym}&interval={mtr_tf}&from={chunk_from}&to={chunk_to}",
                    headers=headers,
                    timeout=6,
                )
                if r.status_code == 429:
                    time.sleep(0.6)
                    r = requests.get(
                        f"https://trader-api.match-trader.com/v1/candles?symbol={sym}&interval={mtr_tf}&from={chunk_from}&to={chunk_to}",
                        headers=headers,
                        timeout=6,
                    )
                if r.status_code != 200:
                    break
                rows = r.json().get("candles", [])
                if not rows:
                    break
                all_c = rows + all_c
                chunk_to = rows[0]["timestamp"] - 1
            if not all_c:
                if cached_c:
                    candles = cached_c["candles"]
                else:
                    return None
            else:
                seen_ts = set()
                candles = []
                for c in sorted(all_c, key=lambda x: x["timestamp"]):
                    if c["timestamp"] in seen_ts:
                        continue
                    seen_ts.add(c["timestamp"])
                    candles.append((float(c["open"]), float(c["close"]), float(c["high"]), float(c["low"])))
                MTR_CANDLE_CACHE[ckey] = {"ts": now_ts, "candles": candles}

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
            prev_close = float(meta.get("chartPreviousClose") or price)
            chg_pct = round(((price - prev_close) / prev_close) * 100, 2) if prev_close else 0.0

            q = data["indicators"]["quote"][0]
            raw_candles = []
            for o, c, h, l in zip(q.get("open", []), q.get("close", []), q.get("high", []), q.get("low", [])):
                if None not in (o, c, h, l):
                    raw_candles.append((float(o), float(c), float(h), float(l)))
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

        return jsonify(
            ok=True, live=True, sym=sym, yf_sym=yf_sym, tf=tf, dec=dec,
            price=round(price, dec), chg_pct=chg_pct, entry=entry, tp=tp, sl=sl, atr=round(atr, dec),
            raw_candles=[[round(o, dec), round(c, dec), round(h, dec), round(l, dec)] for (o, c, h, l) in vis_candles],
            all_closes=[round(x, dec) for x in closes_all],
            ema=ema9,
            ma60=ma60[-show_n:],
            ma120=ma120[-show_n:],
            bbUp=bb_up[-show_n:],
            bbLo=bb_lo[-show_n:],
            macdLine=[round(x, dec) for x in macd_line[-show_n:]],
            macdSig=[round(x, dec) for x in macd_sig[-show_n:]],
            macdHist=macd_hist[-show_n:],
        )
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
        INSERT INTO push_subscriptions (actor, endpoint, sub_json, sym, tf, preset, enabled, created_at)
        VALUES (?, ?, ?, ?, ?, ?, 1, ?)
        ON CONFLICT(endpoint) DO UPDATE SET
            actor=excluded.actor,
            sub_json=excluded.sub_json,
            sym=excluded.sym,
            tf=excluded.tf,
            preset=excluded.preset,
            enabled=1
        """,
        (actor, endpoint, json.dumps(sub, ensure_ascii=False), sym, tf, preset, now_str),
    )
    conn.commit()
    conn.close()
    return jsonify(ok=True)


@app.post("/api/push/unsubscribe")
def push_unsubscribe():
    actor = _resolve_push_actor()
    if not actor:
        return jsonify(ok=False, error="권한이 없습니다."), 403
    data = request.get_json(silent=True) or {}
    endpoint = (data.get("endpoint") or "").strip()
    conn = get_db()
    if endpoint:
        conn.execute("UPDATE push_subscriptions SET enabled=0 WHERE endpoint=?", (endpoint,))
    else:
        conn.execute("UPDATE push_subscriptions SET enabled=0 WHERE actor=?", (actor,))
    conn.commit()
    conn.close()
    return jsonify(ok=True)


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
        tf_label = "전체 분봉(1·5·15·60분)" if r["tf"] == "ALL" else r["tf"]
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
        return f"{s}:{idx}:{price}", f"{emo} {sym} {tf} {desc}", f"참고가 {price} · BB60+MACD Signal"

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


def _push_watcher_loop():
    time.sleep(15)
    port = int(os.environ.get("PORT", 8080))
    all_tfs = ["1m", "5m", "15m", "60m"]
    while True:
        try:
            conn = get_db()
            subs = conn.execute("SELECT * FROM push_subscriptions WHERE enabled=1").fetchall()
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
            if subs:
                pairs = set()
                for r in subs:
                    tfs = all_tfs if r["tf"] == "ALL" else [r["tf"]]
                    for tf_item in tfs:
                        pairs.add((r["sym"], tf_item))
                quotes = {}
                for sym, tf in pairs:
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
                    except Exception:
                        pass
                for r in subs:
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
        except Exception:
            pass
        time.sleep(60)


if not os.environ.get("GSI_DISABLE_WATCHER"):
    threading.Thread(target=_push_watcher_loop, daemon=True).start()


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port)
