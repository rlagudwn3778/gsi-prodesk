import os
from flask import Flask, jsonify, request, send_from_directory
import requests

app = Flask(__name__, static_folder=".")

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


@app.get("/")
def home():
    return send_from_directory(".", "index.html")


@app.get("/api/load")
def load():
    return jsonify(ok=True)


@app.get("/api/quote")
def quote():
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

        raw_candles = raw_candles[-24:]
        if not raw_candles:
            raise ValueError("no candles")

        trs = [h - l for (_, _, h, l) in raw_candles[-10:]]
        atr = sum(trs) / len(trs) if trs else max(price * 0.001, 0.01)

        recent_low = min(c[3] for c in raw_candles[-8:])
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
