import json
import os
import sqlite3
from datetime import datetime, timedelta, timezone
from flask import Flask, jsonify, request, send_from_directory
import requests

app = Flask(__name__, static_folder=".")

DB_PATH = os.environ.get("GSI_DB_PATH", "/tmp/gsi_licenses.db")
ADMIN_PIN = os.environ.get("GSI_ADMIN_PIN", "gsi2026")
KST = timezone(timedelta(hours=9))

SYMBOL_MAP = {
    "US100": "NQ=F",
    "XAUUSD": "GC=F",
    "US30": "YM=F",
    "WTI": "CL=F",
    "BTCUSD": "BTC-USD",
    "EURUSD": "EURUSD=X",
}

INTERVAL_MAP = {
    "1m": ("1m", "1d"),
    "5m": ("5m", "1d"),
    "15m": ("15m", "5d"),
    "60m": ("60m", "5d"),
}


def get_db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS licenses (
            uid TEXT PRIMARY KEY,
            staff_name TEXT NOT NULL DEFAULT 'GSI 전담팀',
            kakao TEXT NOT NULL DEFAULT 'https://open.kakao.com/o/sIJHrmZi',
            tg TEXT NOT NULL DEFAULT 'https://t.me/santagrandpa_note',
            preset TEXT NOT NULL DEFAULT 'alphaview',
            custom_ind TEXT NOT NULL DEFAULT '{}',
            goal_lots REAL NOT NULL DEFAULT 100.0,
            cur_lots REAL NOT NULL DEFAULT 0.0,
            expires_at TEXT NOT NULL,
            locked INTEGER NOT NULL DEFAULT 0,
            updated_at TEXT NOT NULL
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
            created_at TEXT NOT NULL
        )
        """
    )
    conn.commit()
    return conn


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
    }


@app.get("/")
def home():
    return send_from_directory(".", "index.html")


@app.get("/api/load")
def load():
    return jsonify(ok=True)


@app.get("/api/presets")
def list_presets():
    conn = get_db()
    rows = conn.execute("SELECT * FROM presets ORDER BY created_at ASC").fetchall()
    conn.close()
    items = [
        {
            "id": r["id"],
            "name": r["name"],
            "emaFast": r["ema_fast"],
            "emaSlow": r["ema_slow"],
            "bandMult": r["band_mult"],
        }
        for r in rows
    ]
    return jsonify(ok=True, items=items)


@app.post("/api/admin/preset/add")
def add_preset():
    data = request.get_json(silent=True) or {}
    if data.get("pin") != ADMIN_PIN:
        return jsonify(ok=False, error="관리자 비밀번호가 올바르지 않습니다."), 401
    name = (data.get("name") or "").strip()
    if not name:
        return jsonify(ok=False, error="지표 이름을 입력해 주세요."), 400
    pid = "p_" + datetime.now(KST).strftime("%Y%m%d%H%M%S")
    ema_fast = max(2, int(data.get("emaFast", 5)))
    ema_slow = max(3, int(data.get("emaSlow", 20)))
    band_mult = max(0.0, float(data.get("bandMult", 0.4)))
    conn = get_db()
    conn.execute(
        "INSERT INTO presets (id, name, ema_fast, ema_slow, band_mult, created_at) VALUES (?, ?, ?, ?, ?, ?)",
        (pid, name, ema_fast, ema_slow, band_mult, datetime.now(KST).isoformat()),
    )
    conn.commit()
    conn.close()
    return jsonify(ok=True, item={"id": pid, "name": name, "emaFast": ema_fast, "emaSlow": ema_slow, "bandMult": band_mult})


@app.get("/api/license")
def get_license():
    uid = request.args.get("uid", "").strip()
    if not uid:
        # Demo / default view when no uid is specified
        return jsonify(
            ok=True,
            demo=True,
            active=True,
            locked=False,
            expired=False,
            uid="DEMO",
            remHours=72,
        )
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    if not row:
        return jsonify(
            ok=True,
            active=False,
            locked=True,
            expired=False,
            uid=uid,
            reason="등록되지 않았거나 만료된 고객 코드입니다.",
        )
    return jsonify(ok=True, demo=False, **row_to_dict(row))


@app.get("/api/admin/list")
def admin_list():
    pin = request.headers.get("X-Admin-Pin", "")
    if pin != ADMIN_PIN:
        return jsonify(ok=False, error="비밀번호가 올바르지 않습니다."), 401
    conn = get_db()
    rows = conn.execute("SELECT * FROM licenses ORDER BY updated_at DESC").fetchall()
    conn.close()
    return jsonify(ok=True, items=[row_to_dict(r) for r in rows])


@app.post("/api/admin/save")
def admin_save():
    data = request.get_json(silent=True) or {}
    if data.get("pin") != ADMIN_PIN:
        return jsonify(ok=False, error="관리자 비밀번호가 올바르지 않습니다."), 401

    uid = (data.get("uid") or "").strip()
    if not uid:
        return jsonify(ok=False, error="고객 코드(ID)를 입력해 주세요."), 400

    days = float(data.get("days", 3))
    now = datetime.now(KST)
    expires_at = (now + timedelta(days=days)).isoformat()

    conn = get_db()
    existing = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if existing and data.get("keepExpiry"):
        expires_at = existing["expires_at"]

    conn.execute(
        """
        INSERT INTO licenses (uid, staff_name, kakao, tg, preset, custom_ind, goal_lots, cur_lots, expires_at, locked, updated_at)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(uid) DO UPDATE SET
            staff_name=excluded.staff_name,
            kakao=excluded.kakao,
            tg=excluded.tg,
            preset=excluded.preset,
            custom_ind=excluded.custom_ind,
            goal_lots=excluded.goal_lots,
            cur_lots=excluded.cur_lots,
            expires_at=excluded.expires_at,
            locked=excluded.locked,
            updated_at=excluded.updated_at
        """,
        (
            uid,
            (data.get("staffName") or "GSI 전담팀").strip(),
            (data.get("kakao") or "https://open.kakao.com/o/sIJHrmZi").strip(),
            (data.get("tg") or "https://t.me/santagrandpa_note").strip(),
            (data.get("preset") or "alphaview").strip(),
            json.dumps(data.get("customInd") or {}, ensure_ascii=False),
            float(data.get("goalLots", 100)),
            float(data.get("curLots", 0)),
            expires_at,
            1 if data.get("locked") else 0,
            now.isoformat(),
        ),
    )
    conn.commit()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    return jsonify(ok=True, item=row_to_dict(row))


@app.post("/api/admin/toggle")
def admin_toggle():
    data = request.get_json(silent=True) or {}
    if data.get("pin") != ADMIN_PIN:
        return jsonify(ok=False, error="관리자 비밀번호가 올바르지 않습니다."), 401
    uid = (data.get("uid") or "").strip()
    action = data.get("action")
    conn = get_db()
    row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    if not row:
        conn.close()
        return jsonify(ok=False, error="not found"), 404

    now = datetime.now(KST)
    if action == "lock":
        conn.execute("UPDATE licenses SET locked = 1, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action == "unlock":
        conn.execute("UPDATE licenses SET locked = 0, updated_at = ? WHERE uid = ?", (now.isoformat(), uid))
    elif action in ("extend3", "extend7", "extend30"):
        add_d = 3 if action == "extend3" else (7 if action == "extend7" else 30)
        new_exp = (now + timedelta(days=add_d)).isoformat()
        conn.execute("UPDATE licenses SET locked = 0, expires_at = ?, updated_at = ? WHERE uid = ?", (new_exp, now.isoformat(), uid))
    conn.commit()
    updated = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
    conn.close()
    return jsonify(ok=True, item=row_to_dict(updated))


@app.get("/api/quote")
def quote():
    uid = request.args.get("uid", "").strip()
    if uid and uid != "DEMO":
        conn = get_db()
        row = conn.execute("SELECT * FROM licenses WHERE uid = ?", (uid,)).fetchone()
        conn.close()
        if not row:
            return jsonify(ok=False, locked=True, reason="등록되지 않은 고객 코드입니다."), 403
        info = row_to_dict(row)
        if not info["active"]:
            return jsonify(ok=False, locked=True, reason=info["reason"]), 403

    sym = request.args.get("sym", "US100")
    tf = request.args.get("tf", "5m")
    yf_sym = SYMBOL_MAP.get(sym, "NQ=F")
    interval, rng = INTERVAL_MAP.get(tf, ("5m", "1d"))
    dec = 4 if sym == "EURUSD" else 2

    try:
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{yf_sym}?interval={interval}&range={rng}"
        resp = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
        resp.raise_for_status()
        data = resp.json()["chart"]["result"][0]
        meta = data["meta"]
        price = float(meta["regularMarketPrice"])
        prev_close = float(meta.get("chartPreviousClose") or price)
        chg_pct = round(((price - prev_close) / prev_close) * 100, 2) if prev_close else 0.0

        q = data["indicators"]["quote"][0]
        opens = q.get("open", [])
        closes = q.get("close", [])
        highs = q.get("high", [])
        lows = q.get("low", [])

        raw_candles = []
        for o, c, h, l in zip(opens, closes, highs, lows):
            if None not in (o, c, h, l):
                raw_candles.append((float(o), float(c), float(h), float(l)))

        raw_candles = raw_candles[-40:]
        if not raw_candles:
            raise ValueError("no candles")

        trs = [h - l for (_, _, h, l) in raw_candles[-12:]]
        atr = sum(trs) / len(trs) if trs else max(price * 0.001, 0.01)

        recent_low = min(c[3] for c in raw_candles[-10:])
        entry = round((recent_low + price) / 2, dec)
        sl_dist = max(round(atr * 1.35, dec), round(price - recent_low, dec) * 0.65)
        sl = round(entry - sl_dist, dec)
        tp = round(entry + sl_dist * 2.0, dec)

        closes_only = [c[1] for c in raw_candles]
        ema = []
        k = 2 / (9 + 1)
        prev_e = closes_only[0]
        for cl in closes_only:
            prev_e = cl * k + prev_e * (1 - k)
            ema.append(prev_e)

        return jsonify(
            ok=True,
            live=True,
            sym=sym,
            yf_sym=yf_sym,
            tf=tf,
            dec=dec,
            price=round(price, dec),
            chg_pct=chg_pct,
            entry=entry,
            tp=tp,
            sl=sl,
            atr=round(atr, dec),
            raw_candles=[[round(o, dec), round(c, dec), round(h, dec), round(l, dec)] for (o, c, h, l) in raw_candles],
            ema=[round(e, dec) for e in ema],
        )
    except Exception as e:
        return jsonify(ok=False, error=str(e)), 502


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port)
