import json
import os
import random
import re
import sqlite3
import string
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

    if not seed or not experience or not symbols or not name or not phone or not agreed:
        return jsonify(ok=False, error="필수 항목을 모두 입력해 주세요."), 400

    sym_str = ", ".join(str(x) for x in symbols)
    inv_str = ", ".join(str(x) for x in other_invest)
    now_str = datetime.now(KST).strftime("%Y-%m-%d %H:%M")

    conn = get_db()
    conn.execute(
        """
        INSERT INTO applications (seed, experience, symbols, other_symbols, other_invest, name, phone, agreed, source, created_at)
        VALUES (?, ?, ?, ?, ?, ?, ?, 1, ?, ?)
        """,
        (seed, experience, sym_str, other_symbols, inv_str, name, phone, source, now_str),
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
        if extra_note:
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


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port)
