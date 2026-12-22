"""Rennradplaner 4.0 - lokaler Helfer.

Start: Desktop-Symbol "Rennradplaner 4" oder "Rennradplaner 4 starten.bat". Nur Python-Standardbibliothek (ab 3.9).
Aufgaben: Seite ausliefern, externe Dienste buendeln und zwischenspeichern, Strassennetz und Anstiege
aufbereiten, Touren auf dem eigenen Netz planen.
"""
import array
import bisect
import gzip
import hashlib
import heapq
import http.server
import json
import math
import os
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse as up
import urllib.request as ur
import webbrowser
import zlib

VERSION = "4.0-C8"
PORT = int(os.environ.get("RENNRAD_PORT") or 8765)
ORIGIN = "http://127.0.0.1:%d" % PORT
APP = os.path.dirname(os.path.abspath(__file__))
WIN = os.name == "nt"
NOWIN = 0x08000000 if WIN else 0
UA = "Rennradplaner/%s (privat, lokal)" % VERSION
HOME = os.environ.get("RENNRAD_DATEN") or os.path.join(
    (os.environ.get("LOCALAPPDATA") if WIN else os.path.join(os.path.expanduser("~"), ".local", "share")) or APP, "Rennradplaner")
DATA, CACHE, NETZ = (os.path.join(HOME, x) for x in ("data", "cache", "netz"))
LOG = os.path.join(HOME, "start.log")
for _d in (DATA, CACHE, NETZ):
    os.makedirs(_d, exist_ok=True)
STORES = ("routen4", "einstellungen4", "sperren4")   # eigene Namen, damit S3.0-Daten unberuehrt bleiben
LOCK, LOGLOCK = threading.Lock(), threading.Lock()
INFO = {"desktop": "wird geprüft …"}


# ------------------------------------------------------------------ Grundlagen
def log(msg):
    zeile = "%s %s" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg)
    with LOGLOCK:
        try:
            if os.path.exists(LOG) and os.path.getsize(LOG) > 1_000_000:
                os.replace(LOG, LOG + ".alt")
            with open(LOG, "a", encoding="utf-8") as f:
                f.write(zeile + "\n")
        except OSError:
            pass
    try:
        print(zeile, flush=True)
    except Exception:
        pass


def schreibe(pfad, daten):
    """Atomar schreiben; Virenscanner und Synchronisierung sperren Dateien unter Windows kurzzeitig."""
    tmp = "%s.%d.%d.tmp" % (pfad, os.getpid(), threading.get_ident())
    with open(tmp, "wb") as f:
        f.write(daten)
    for i in range(10):
        try:
            os.replace(tmp, pfad)
            return
        except PermissionError:
            time.sleep(0.1 * (i + 1))
    shutil.copyfile(tmp, pfad)
    try:
        os.remove(tmp)
    except OSError:
        pass


def lies_json(pfad, standard):
    try:
        with open(pfad, "r", encoding="utf-8-sig") as f:
            return json.load(f)
    except (OSError, ValueError):
        return standard


def jdump(o):
    return json.dumps(o, ensure_ascii=False, separators=(",", ":")).encode()


KONFIG = {"quellen": [], "fehler": []}
_ALIAS = {"maptiler_api_key": ("maptiler_api_key", "maptiler_key", "maptiler", "MAPTILER_API_KEY", "MAPTILER_KEY"),
          "tomtom_api_key": ("tomtom_api_key", "tomtom_key", "tomtom", "TOMTOM_API_KEY"),
          "rwgps_api_key": ("rwgps_api_key", "rwgps_key", "RWGPS_API_KEY"),
          "rwgps_auth_token": ("rwgps_auth_token", "rwgps_token", "RWGPS_AUTH_TOKEN")}


def _json_tolerant(pfad):
    """config.json lesen; Kommentare (//) und Kommas vor } oder ] werden toleriert, damit Handbearbeitung nicht alles bricht."""
    try:
        with open(pfad, "r", encoding="utf-8-sig") as f:
            txt = f.read()
    except OSError:
        return None
    try:
        return json.loads(txt)
    except ValueError:
        try:
            ohne = re.sub(r'(?m)^\s*//.*$', "", txt)
            return json.loads(re.sub(r",\s*([}\]])", r"\1", ohne))
        except ValueError as e:
            KONFIG["fehler"].append("%s ist kein gültiges JSON: %s" % (pfad, e))
            return None


def _normal(d):
    out = {}
    for ziel, namen in _ALIAS.items():
        for n in namen:
            v = d.get(n)
            if isinstance(v, str) and v.strip():
                out[ziel] = v.strip()
                break
    return out


def _config():
    """Schluessel dauerhaft im Datenordner (ueberleben Updates). config.json im Programmordner (oder eine Ebene darueber,
    falls die ZIP verschachtelt entpackt wurde) ergaenzt fehlende Schluessel und ueberschreibt sie, wenn sie neuer ist."""
    dauer = os.path.join(HOME, "config.json")
    c = _json_tolerant(dauer)
    c = _normal(c) if isinstance(c, dict) else {}
    if c:
        KONFIG["quellen"].append({"pfad": dauer, "schluessel": sorted(c)})
    t_dauer = os.path.getmtime(dauer) if os.path.exists(dauer) else 0
    geaendert = False
    for prog in (os.path.join(APP, "config.json"), os.path.join(os.path.dirname(APP), "config.json")):
        p = _json_tolerant(prog)
        p = _normal(p) if isinstance(p, dict) else {}
        if not p:
            continue
        KONFIG["quellen"].append({"pfad": prog, "schluessel": sorted(p)})
        neuer = os.path.getmtime(prog) > t_dauer
        for k, v in p.items():
            if k not in c or (neuer and c[k] != v):
                c[k] = v
                geaendert = True
    if geaendert:
        try:
            schreibe(dauer, json.dumps(c, ensure_ascii=False, indent=2).encode())
        except OSError as e:
            KONFIG["fehler"].append("Datenordner nicht beschreibbar: %s" % e)
    return c


CFG = _config()


def key(name):
    v = CFG.get(name)
    return v if isinstance(v, str) else ""


class Fehler(Exception):
    def __init__(self, code, text):
        super().__init__(text)
        self.code = code


def kurz(text, n=140):
    """Fehlertext lesbar machen: keine Binaerdaten, kein HTML."""
    if isinstance(text, bytes):
        if text[:4] == b"\x89PNG" or text[:2] == b"\xff\xd8":
            return "Antwort war ein Bild statt einer Meldung"
        text = text.decode("utf-8", "replace")
    text = str(text)
    if "CERTIFICATE_VERIFY_FAILED" in text:
        return "Zertifikat dieses Servers wird nicht akzeptiert"
    text = re.sub(r"<urlopen error (.*)>", r"\1", text)
    text = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", text)).strip()
    return text[:n]


USAGE = lies_json(os.path.join(DATA, "usage.json"), {})
if not isinstance(USAGE, dict) or USAGE.get("tag") != time.strftime("%Y-%m-%d"):
    USAGE = {"tag": time.strftime("%Y-%m-%d")}
_USAGE_T = [0.0]


def zaehle(art, treffer=False):
    with LOCK:
        if USAGE.get("tag") != time.strftime("%Y-%m-%d"):
            USAGE.clear()
            USAGE["tag"] = time.strftime("%Y-%m-%d")
        k = art + ("_cache" if treffer else "")
        USAGE[k] = USAGE.get(k, 0) + 1
        if time.time() - _USAGE_T[0] < 5:
            return
        _USAGE_T[0] = time.time()
        snap = jdump(USAGE)
    try:
        schreibe(os.path.join(DATA, "usage.json"), snap)
    except OSError:
        pass


# ------------------------------------------------------------------ Zwischenspeicher und Abruf
def _cpfad(s):
    h = hashlib.sha256(s.encode()).hexdigest()
    return os.path.join(CACHE, h[:2], h)


def cache_get(s, ttl):
    p = _cpfad(s)
    try:
        if ttl and time.time() - os.path.getmtime(p) < ttl:
            with open(p, "rb") as f:
                return f.read()
    except OSError:
        pass
    return None


def cache_put(s, daten):
    p = _cpfad(s)
    try:
        os.makedirs(os.path.dirname(p), exist_ok=True)
        schreibe(p, daten)
    except OSError as e:
        log("   Cache nicht geschrieben: %s" % e)


def hole(url, methode="GET", daten=None, kopf=None, timeout=40):
    k = {"User-Agent": UA, "Accept-Encoding": "gzip"}
    k.update(kopf or {})
    try:
        with ur.urlopen(ur.Request(url, data=daten, headers=k, method=methode), timeout=timeout) as r:
            body = r.read(300_000_000)
            if r.headers.get("Content-Encoding") == "gzip":
                body = gzip.decompress(body)
            return r.status, body, r.headers.get("Content-Type", "")
    except urllib.error.HTTPError as e:
        try:
            body = e.read(2000)
        except Exception:
            body = b""
        raise Fehler(e.code, ("HTTP %d %s" % (e.code, kurz(body) if body else "")).strip())
    except Fehler:
        raise
    except Exception as e:
        raise Fehler(502, "%s nicht erreichbar: %s" % (up.urlsplit(url).netloc, kurz(e)))


def hole_cache(art, url, ttl, methode="GET", daten=None, kopf=None, schluessel=None, pruefe=None, timeout=40, alt_ok=False):
    """Abruf mit Zwischenspeicher. alt_ok: bei Stoerung auch abgelaufene Daten liefern."""
    s = schluessel or (methode + "|" + url + "|" + hashlib.sha256(daten or b"").hexdigest())
    alt = cache_get(s, ttl)
    if alt is not None and (pruefe is None or pruefe(alt)):
        zaehle(art, True)
        return alt, True
    try:
        _, body, _ = hole(url, methode, daten, kopf, timeout)
    except Fehler:
        alt = cache_get(s, 3650 * 86400) if alt_ok else None
        if alt is not None and (pruefe is None or pruefe(alt)):
            zaehle(art, True)
            return alt, True
        raise
    if pruefe is not None and not pruefe(body):
        raise Fehler(502, "Ungültige Antwort von %s: %s" % (up.urlsplit(url).netloc, kurz(body[:200], 100)))
    zaehle(art)
    if ttl:
        cache_put(s, body)
    return body, False


def ist_json(b):
    return b[:1] in (b"{", b"[")


def hav(lon1, lat1, lon2, lat2):
    r = math.pi / 180
    s = math.sin((lat2 - lat1) * r / 2) ** 2 + math.cos(lat1 * r) * math.cos(lat2 * r) * math.sin((lon2 - lon1) * r / 2) ** 2
    return 12742000 * math.asin(min(1.0, math.sqrt(s)))


# ------------------------------------------------------------------ Wetter (Open-Meteo, ohne Schluessel)
def wetter(lat, lon):
    par = {"latitude": "%.3f" % lat, "longitude": "%.3f" % lon, "timezone": "Europe/Berlin", "forecast_days": 3,
           "current": "temperature_2m,wind_speed_10m,wind_direction_10m,wind_gusts_10m",
           "hourly": "temperature_2m,apparent_temperature,precipitation_probability,precipitation,wind_speed_10m,wind_direction_10m,wind_gusts_10m,is_day",
           "daily": "sunrise,sunset"}
    return hole_cache("wetter", "https://api.open-meteo.com/v1/forecast?" + up.urlencode(par), 1800, pruefe=ist_json)


# ------------------------------------------------------------------ Ortssuche (Photon, Komoot)
def _ort(f):
    p, c = f.get("properties") or {}, (f.get("geometry") or {}).get("coordinates") or [None, None]
    teil1 = p.get("name") or " ".join(x for x in (p.get("street"), p.get("housenumber")) if x)
    teil2 = " ".join(x for x in (p.get("postcode"), p.get("city") or p.get("town") or p.get("village")) if x)
    return {"name": ", ".join(x for x in (teil1, teil2, p.get("state")) if x), "lon": c[0], "lat": c[1], "art": p.get("osm_value") or ""}


def ortssuche(q, lat, lon):
    par = {"q": q, "lang": "de", "limit": 6}
    if lat and lon:
        par.update(lat="%.3f" % float(lat), lon="%.3f" % float(lon), location_bias_scale="0.3")
    body, _ = hole_cache("ortssuche", "https://photon.komoot.io/api/?" + up.urlencode(par), 30 * 86400, pruefe=ist_json, alt_ok=True)
    return [_ort(f) for f in json.loads(body).get("features", [])]


def ortsname(lat, lon):
    body, _ = hole_cache("ortssuche", "https://photon.komoot.io/reverse?" + up.urlencode({"lat": "%.5f" % lat, "lon": "%.5f" % lon, "lang": "de"}),
                         30 * 86400, pruefe=ist_json, alt_ok=True)
    f = json.loads(body).get("features") or []
    return _ort(f[0]) if f else {"name": "", "lon": lon, "lat": lat, "art": ""}


# ------------------------------------------------------------------ Baustellen und Vollsperrungen (TomTom Incident Details v5)
TT_FELDER = ("{incidents{type,geometry{type,coordinates},properties{id,iconCategory,magnitudeOfDelay,events{description,code},"
             "startTime,endTime,from,to,length,delay,roadNumbers,timeValidity}}}")


def _tt_kachel(s, w, n, e):
    url = "https://api.tomtom.com/traffic/services/5/incidentDetails?" + up.urlencode({
        "key": key("tomtom_api_key"), "bbox": "%s,%s,%s,%s" % (w, s, e, n), "fields": TT_FELDER,
        "language": "de-DE", "categoryFilter": "8,9", "timeValidityFilter": "present,future"})
    body, _ = hole_cache("tomtom", url, 3600, schluessel="tt5|%s,%s,%s,%s" % (s, w, n, e), pruefe=lambda b: b'"incidents"' in b[:200], timeout=20)
    return json.loads(body).get("incidents", [])


def baustellen(s, w, n, e):
    if not key("tomtom_api_key"):
        return {"features": [], "hinweis": "Kein TomTom-Schlüssel in config.json."}
    if (n - s) * (e - w) > 2.5:
        raise Fehler(400, "Ausschnitt zu groß")
    feats, gesehen, hinweis = [], set(), ""
    g = 0.5
    for i in range(int(math.floor(s / g)), int(math.ceil(n / g))):
        for k in range(int(math.floor(w / g)), int(math.ceil(e / g))):
            try:
                inc = _tt_kachel(i * g, k * g, (i + 1) * g, (k + 1) * g)
            except Fehler as ex:
                hinweis = "TomTom: " + kurz(ex)
                continue
            for x in inc:
                p, geo = x.get("properties") or {}, x.get("geometry") or {}
                if not geo.get("coordinates") or p.get("id") in gesehen:
                    continue
                gesehen.add(p.get("id"))
                voll = p.get("iconCategory") == 8
                feats.append({"type": "Feature", "geometry": geo, "properties": {
                    "id": p.get("id"), "art": "sperrung" if voll else "baustelle",
                    "titel": (" ".join(p.get("roadNumbers") or []) + " " if p.get("roadNumbers") else "") + ("Vollsperrung" if voll else "Baustelle"),
                    "details": "; ".join(v.get("description", "") for v in p.get("events") or [] if v.get("description")),
                    "abschnitt": "%s – %s" % (p["from"], p["to"]) if p.get("from") and p.get("to") else "",
                    "von": (p.get("startTime") or "")[:10] or None, "bis": (p.get("endTime") or "")[:10] or None,
                    "geplant": p.get("timeValidity") == "future", "laenge_m": p.get("length")}})
    return {"features": feats, "hinweis": hinweis}


# ------------------------------------------------------------------ MapTiler ueber den Helfer (Schluessel bleibt lokal, Kacheln 30 Tage gespeichert)
MT = {"kopf": None, "ok": None, "meldung": "", "t": 0}
MT_PFAD = re.compile(r"^(maps|tiles|fonts|data)/[\w\-./ %,]+$")


def mt_holen(pfad, query=""):
    if not key("maptiler_api_key"):
        raise Fehler(400, "Kein MapTiler-Schlüssel in config.json")
    if not MT_PFAD.match(pfad) or ".." in pfad:
        raise Fehler(404, "Pfad nicht erlaubt")
    q = [x for x in up.parse_qsl(query) if x[0] != "key"]
    url = "https://api.maptiler.com/%s?%s" % (up.quote(pfad, safe="/,-_."), up.urlencode(q + [("key", key("maptiler_api_key"))]))
    ist_meta = pfad.endswith(".json")
    letzte = None
    for kopf in ([MT["kopf"]] if MT["kopf"] is not None else [{"Origin": ORIGIN, "Referer": ORIGIN + "/"}, {}]):
        try:
            body, hit = hole_cache("maptiler", url, 86400 if ist_meta else 30 * 86400, kopf=kopf,
                                   schluessel="mt|%s?%s" % (pfad, up.urlencode(q)), alt_ok=True)
            MT["kopf"] = kopf
            break
        except Fehler as e:
            letzte = e
    else:
        raise letzte
    if ist_meta:
        def umleiten(m):
            teile = up.urlsplit(m.group(0))
            q2 = up.urlencode([x for x in up.parse_qsl(teile.query, keep_blank_values=True) if x[0] != "key"], safe="{}")
            return ORIGIN + "/api/mt/" + teile.path.lstrip("/") + ("?" + q2 if q2 else "")
        body = re.sub(r"https://api\.maptiler\.com/[^\"'\s]*", umleiten, body.decode("utf-8")).encode()
    return body, hit


MT_STILE = ("streets-v2-light", "streets-v4-light", "streets-v2", "streets-v4", "dataviz-light", "topo-v2", "outdoor-v2", "hybrid")


def mt_pruefen(stil="streets-v2-light", neu=False):
    """Echte Probe: eine Rasterkachel des gewaehlten Stils ueber den Helfer holen. Liefert Ursache statt nur ok/nicht ok."""
    if not key("maptiler_api_key"):
        return {"ok": False, "schluessel": False, "stil": stil, "meldung": "Kein MapTiler-Schlüssel gefunden (weder im Datenordner noch in config.json im Programmordner)."}
    stil = stil if stil in MT_STILE else "streets-v2-light"
    if not neu and MT["ok"] is not None and MT.get("stil") == stil and time.time() - MT["t"] < 600:
        return {"ok": MT["ok"], "schluessel": True, "stil": stil, "meldung": MT["meldung"], "ersatz": MT.get("ersatz")}
    def probe(s):
        mt_holen("maps/%s/5/16/10.%s" % (s, "jpg" if s == "hybrid" else "png"))
    ersatz = None
    try:
        probe(stil)
        MT.update(ok=True, meldung="")
    except Fehler as e:
        if e.code in (401, 403):
            meldung = ("MapTiler lehnt den Schlüssel ab (HTTP %d). Im MapTiler-Konto beim Schlüssel unter „Allowed HTTP origins“ "
                       "entweder nichts eintragen oder 127.0.0.1 ergänzen. Antwort: %s" % (e.code, kurz(e, 120)))
        elif e.code in (400, 404):
            meldung = "Kartenstil „%s“ liefert HTTP %d." % (stil, e.code)
            for s in MT_STILE:                         # anderen hellen Stil suchen, der funktioniert
                if s == stil:
                    continue
                try:
                    probe(s)
                    ersatz = s
                    meldung += " Ersatz „%s“ funktioniert und wird verwendet." % s
                    break
                except Fehler:
                    continue
        else:
            meldung = "MapTiler nicht erreichbar: " + kurz(e, 160)
        MT.update(ok=bool(ersatz), meldung=meldung)
        log("!  MapTiler-Prüfung (%s): %s" % (stil, meldung))
    MT.update(t=time.time(), stil=stil, ersatz=ersatz)
    return {"ok": MT["ok"], "schluessel": True, "stil": stil, "meldung": MT["meldung"], "ersatz": ersatz}


# ------------------------------------------------------------------ Ride with GPS (API v1, Abfragen wie in S3.0 erprobt)
RW = "https://ridewithgps.com"


def rw_ok():
    return bool(key("rwgps_api_key") and key("rwgps_auth_token"))


def rw_kopf(**extra):
    return dict({"x-rwgps-api-key": key("rwgps_api_key"), "x-rwgps-auth-token": key("rwgps_auth_token"), "Accept": "application/json"}, **extra)


def rw_get(pfad, ttl=0):
    body, _ = hole_cache("rwgps", RW + pfad, ttl, kopf=rw_kopf(), schluessel="rwgps|" + pfad, pruefe=ist_json)
    return json.loads(body)


def rw_liste(maximum):
    ids, seite = [], 1
    while seite <= 10 and len(ids) < maximum:
        j = rw_get("/api/v1/trips.json?page=%d" % seite)
        trips = j.get("trips", [])
        trips.sort(key=lambda t: str(t.get("departed_at") or t.get("created_at") or ""), reverse=True)
        ids += [t["id"] for t in trips if t.get("id")]
        if not trips or not ((j.get("meta") or {}).get("pagination") or {}).get("next_page_url"):
            break
        seite += 1
    return ids[:maximum]


def rw_fahrt(tid):
    """Fahrt von Ride with GPS (30 Tage gespeichert). Punkt: [lon, lat, hoehe, zeit, puls, watt, kadenz, tempo_kmh, temperatur]."""
    t = rw_get("/api/v1/trips/%d.json" % tid, ttl=30 * 86400).get("trip") or {}
    pts = [[p.get("x"), p.get("y"), p.get("e"), p.get("t"), p.get("h"), p.get("p"), p.get("c"), p.get("s"), p.get("T")]
           for p in t.pop("track_points", None) or [] if p.get("x") is not None and p.get("y") is not None]
    meta = {k: t.get(k) for k in ("id", "name", "departed_at", "distance", "elevation_gain", "elevation_loss", "moving_time", "duration",
                                  "avg_speed", "max_speed", "avg_hr", "max_hr", "avg_watts", "max_watts", "avg_cad", "max_cad", "calories",
                                  "activity_type", "description")}
    # Geraete- und Quellangaben: RWGPS benennt sie je nach Upload unterschiedlich, daher alle passenden einfachen Felder uebernehmen
    meta["geraet"] = {k: v for k, v in t.items() if isinstance(v, (str, int, float)) and not isinstance(v, bool) and v not in ("", None)
                      and any(w in k.lower() for w in ("device", "source", "gear", "sensor", "power_meter", "heart_rate_monitor"))}
    return {"trip": meta, "pts": pts}


def fahrten_abgleich(anzahl):
    """Die letzten Fahrten holen und kompakt in rides.json ablegen (Strecke alle ca. 50 m)."""
    if not rw_ok():
        raise Fehler(400, "Ride with GPS ist in config.json nicht eingerichtet")
    pfad = os.path.join(DATA, "rides.json")
    alt = lies_json(pfad, [])
    alt = fahrten_bereinigen(alt if isinstance(alt, list) else [])
    bekannt = {r["id"]: r for r in alt if r.get("id")}
    neu = 0
    for tid in rw_liste(anzahl):
        if tid in bekannt and bekannt[tid].get("c") and "zeit_s" in bekannt[tid]:     # S3.0-Eintraege einmal neu holen
            continue
        f = rw_fahrt(int(tid))
        c, letzte = [], None
        for p in f["pts"]:
            if letzte is None or hav(letzte[0], letzte[1], p[0], p[1]) >= 50:
                c.append([round(p[0], 5), round(p[1], 5)])
                letzte = p
        m = f["trip"]
        bekannt[tid] = {"id": tid, "name": m.get("name"), "date": (m.get("departed_at") or "")[:10],
                        "km": round((m.get("distance") or 0) / 1000, 1), "hm": round(m.get("elevation_gain") or 0),
                        "zeit_s": m.get("moving_time"), "watt": m.get("avg_watts"), "puls": m.get("avg_hr"), "c": c}
        neu += 1
    liste = fahrten_bereinigen(list(bekannt.values()) + [r for r in alt if not r.get("id")])
    schreibe(pfad, jdump(liste))
    FAHRTEN["zellen"] = None
    return {"neu": neu, "gesamt": len(liste)}


def _rw_id(x):
    """RWGPS-Trip-ID als int: 12345, "12345" und "rw12345" (S3.0) -> 12345; alles andere -> None."""
    m = re.fullmatch(r"(?:rw)?(\d{3,})", str(x or "").strip())
    return int(m.group(1)) if m else None


def fahrten_bereinigen(liste):
    """IDs vereinheitlichen, gleiche IDs zusammenfuehren (vollstaendiger C5-Eintrag vor S3.0-Eintrag), Dubletten ohne ID entfernen."""
    nach_id, ohne = {}, []
    for r in liste:
        if not isinstance(r, dict):
            continue
        r = dict(r, id=_rw_id(r.get("id")), date=str(r.get("date") or "")[:10])
        if r["id"] is None:
            r.pop("id")
            ohne.append(r)
            continue
        alt = nach_id.get(r["id"])
        if alt is None or ("zeit_s" in r and "zeit_s" not in alt):
            nach_id[r["id"]] = r
    return sorted(fahrten_entdoppeln(list(nach_id.values()) + ohne), key=lambda x: x.get("date") or "", reverse=True)


def _gleiche_fahrt(a, b):
    """Gleiches Datum, Distanz hoechstens 3 % (mind. 0,5 km) abweichend und Start hoechstens 500 m auseinander."""
    if not a.get("date") or str(a.get("date"))[:10] != str(b.get("date") or "")[:10]:
        return False
    ka, kb = a.get("km") or 0, b.get("km") or 0
    if abs(ka - kb) > max(0.5, 0.03 * max(ka, kb)):
        return False
    ca, cb = a.get("c") or [], b.get("c") or []
    return not (ca and cb) or hav(ca[0][0], ca[0][1], cb[0][0], cb[0][1]) <= 500


def fahrten_entdoppeln(liste):
    """Eintraege mit RWGPS-ID haben Vorrang. Aeltere Eintraege ohne ID (S3.0) bleiben nur, wenn keine ID-Fahrt dazu passt."""
    mit = [r for r in liste if r.get("id")]
    ohne = []
    for r in liste:
        if not r.get("id") and not any(_gleiche_fahrt(r, m) for m in mit + ohne):
            ohne.append(r)
    return mit + ohne


def rw_route(name, gpx):
    pts = [{"y": float(a), "x": float(b), **({"e": float(e)} if e else {})}
           for a, b, e in re.findall(r'<trkpt[^>]*lat="([-\d.]+)"[^>]*lon="([-\d.]+)"[^>]*>(?:\s*<ele>([-\d.]+)</ele>)?', gpx)]
    if len(pts) < 2:
        raise Fehler(400, "GPX enthält keine Trackpunkte")
    body = jdump({"route": {"name": name[:200], "track_points": pts}})
    _, antwort, _ = hole(RW + "/api/v1/routes.json", "POST", body, rw_kopf(**{"Content-Type": "application/json"}), timeout=60)
    zaehle("rwgps_upload")
    r = json.loads(antwort or b"{}")
    r = r.get("route") or r
    if not r.get("id"):
        raise Fehler(502, "Ride with GPS hat keine Routen-ID geliefert")
    return {"status": "neu", "id": r["id"], "html_url": "%s/routes/%s" % (RW, r["id"])}


# ------------------------------------------------------------------ Eigene Fahrten als Rasterzellen (ca. 30 m) fuer "schon gefahren"
FAHRTEN = {"zellen": None, "tempo": None}


def _zelle(lon, lat):
    return (int(math.floor(lat / 0.0003)), int(math.floor(lon / 0.00045)))


def fahrten_zellen():
    if FAHRTEN["zellen"] is None:
        z, km, sek = set(), 0.0, 0.0
        for r in lies_json(os.path.join(DATA, "rides.json"), []) or []:
            if not isinstance(r, dict):
                continue
            c = r.get("c") or []
            for a, b in zip(c, c[1:]):
                n = max(1, int(hav(a[0], a[1], b[0], b[1]) // 20))
                for i in range(n + 1):
                    z.add(_zelle(a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n))
            if r.get("zeit_s") and r.get("km"):
                km += r["km"]; sek += r["zeit_s"]
        FAHRTEN["zellen"] = z
        FAHRTEN["tempo"] = round(km / (sek / 3600), 1) if sek > 3600 else None
    return FAHRTEN["zellen"]


# ------------------------------------------------------------------ Befahrbarkeit und Belag (reine Funktion, getestet)
# Klasse je Weg: 0 Rennrad (glatt), 1 Rennrad rau (glattes Pflaster), 2 Schotter/Kopfsteinpflaster, 3 ungeeignet.
K_RR, K_RAU, K_SCH, K_NEIN = 0, 1, 2, 3
MODI = {"strasse": 1, "schotter": 2, "alles": 2}

_S_GLATT = {"asphalt", "paved", "concrete", "chipseal", "concrete:plates", "concrete:lanes", "metal", "wood", "rubber", "tartan", "acrylic"}
_S_RAU = {"paving_stones", "paving_stones:lanes", "bricks", "grass_paver"}
_S_PFLASTER = {"sett", "cobblestone", "cobblestone:flattened", "unhewn_cobblestone"}
_S_SCHOTTER = {"compacted", "fine_gravel", "gravel", "pebblestone", "unpaved", "rock", "shells"}
_S_NEIN = {"ground", "dirt", "earth", "grass", "sand", "mud", "woodchips", "soil", "clay", "snow", "ice", "stepping_stones"}
_SMOOTH = {"excellent": 0, "good": 0, "intermediate": 1, "bad": 2, "very_bad": 2, "horrible": 3, "very_horrible": 3, "impassable": 3}
_RAD_JA = {"yes", "designated", "permissive", "official"}
_STRASSE = {"trunk", "primary", "secondary", "tertiary", "unclassified", "residential", "living_street", "road", "service",
            "trunk_link", "primary_link", "secondary_link", "tertiary_link"}
_WEG = {"footway", "path", "pedestrian", "bridleway"}


def belag(t):
    hw = t.get("highway", "")
    rad = t.get("bicycle", "")
    if hw in ("motorway", "motorway_link", "steps", "construction", "proposed", "platform", "corridor", "elevator", "via_ferrata", "raceway") \
            or t.get("motorroad") == "yes" or rad in ("no", "dismount", "use_sidepath") or t.get("area") == "yes":
        return K_NEIN, True, "für Fahrräder nicht erlaubt" if rad in ("no", "dismount", "use_sidepath") or t.get("motorroad") == "yes" else "kein Fahrweg"
    if rad not in _RAD_JA:
        for k in ("access", "vehicle"):
            if t.get(k) in ("no", "private"):
                return K_NEIN, True, "Zufahrt nicht erlaubt"
        if hw in _WEG:
            return K_NEIN, True, "Fußweg ohne Radfreigabe"
    if t.get("mtb") == "only":
        return K_NEIN, True, "nur Mountainbike"
    s = t.get("surface", "").split(";")[0].strip()
    sm = _SMOOTH.get(t.get("smoothness", ""))
    if s in _S_GLATT:
        k, sicher, grund = K_RR, True, "Asphalt/Beton"
    elif s in _S_RAU:
        k, sicher, grund = K_RAU, True, "Pflaster (glatt)"
    elif s in _S_PFLASTER:
        k, sicher, grund = (K_NEIN if s == "unhewn_cobblestone" else K_SCH), True, "Kopfsteinpflaster"
        if s == "cobblestone:flattened" or (s == "sett" and sm is not None and sm <= 1):
            k, grund = K_RAU, "Pflaster (eben)"
    elif s in _S_SCHOTTER:
        k, sicher, grund = K_SCH, True, "Schotter/wassergebunden"
    elif s in _S_NEIN:
        k, sicher, grund = K_NEIN, True, "Erd-/Graspfad"
    elif s:
        k, sicher, grund = K_SCH, False, "Belag „%s“" % s
    else:
        tt = t.get("tracktype", "")
        if hw in _STRASSE:
            k, sicher, grund = K_RR, hw not in ("service", "road"), "Straße (Asphalt angenommen)"
        elif hw == "cycleway" or (hw in _WEG and rad in ("designated", "official")):
            k, sicher, grund = K_RR, False, "Radweg (Belag nicht erfasst)"
        elif hw == "track":
            k, sicher, grund = {"grade1": (K_RR, False, "Wirtschaftsweg, fest"), "grade2": (K_SCH, False, "Wirtschaftsweg, Schotter"),
                                "grade3": (K_SCH, False, "Wirtschaftsweg, gemischt"), "grade4": (K_NEIN, True, "Feldweg, weich"),
                                "grade5": (K_NEIN, True, "Feldweg, weich")}.get(tt, (K_SCH, False, "Wirtschaftsweg (Belag nicht erfasst)"))
        elif hw in _WEG:
            k, sicher, grund = K_SCH, False, "Weg mit Radfreigabe (Belag nicht erfasst)"
        else:
            k, sicher, grund = K_NEIN, False, "unbekannter Wegtyp"
    if sm is not None and sm > k and not (k == K_RR and sm == 1):
        k, sicher, grund = max(k, sm if sm < 3 else K_NEIN), True, grund + ", Zustand „%s“" % t.get("smoothness")
    if hw == "track" and t.get("tracktype") in ("grade4", "grade5") and k < K_NEIN and s not in _S_GLATT:
        k, grund = K_NEIN, grund + ", Feldweg"
    return k, sicher, grund


def einbahn(t):
    """1 = nur in Zeichenrichtung, -1 = nur dagegen, 0 = beide Richtungen (Fahrrad)."""
    if t.get("oneway:bicycle") == "no" or t.get("cycleway") in ("opposite", "opposite_lane", "opposite_track") \
            or t.get("cycleway:left") in ("opposite_lane", "opposite_track"):
        return 0
    o = t.get("oneway:bicycle") or t.get("oneway", "")
    if o in ("yes", "true", "1"):
        return 1
    if o == "-1":
        return -1
    if t.get("junction") in ("roundabout", "circular") and o != "no":
        return 1
    return 0


RANG = {"trunk": 3, "trunk_link": 3, "primary": 3, "primary_link": 3, "secondary": 2, "secondary_link": 2, "tertiary": 1, "tertiary_link": 1}


# ------------------------------------------------------------------ Gelaendehoehen fuer das Netz (Terrarium-Kacheln, frei, ohne Schluessel)
TZ = 12
_TER = {}
_TER_LOCK = threading.Lock()


def png_rgb(b):
    """Minimaler PNG-Decoder fuer 8-Bit RGB/RGBA ohne Interlacing (Format der Terrarium-Kacheln)."""
    if b[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("kein PNG")
    i, idat, w, h, bpp = 8, [], 0, 0, 3
    while i < len(b):
        n, typ = struct.unpack(">I4s", b[i:i + 8])
        d = b[i + 8:i + 8 + n]
        if typ == b"IHDR":
            w, h, tiefe, farbe, _, _, il = struct.unpack(">IIBBBBB", d)
            if tiefe != 8 or farbe not in (2, 6) or il:
                raise ValueError("PNG-Format nicht unterstuetzt")
            bpp = 3 if farbe == 2 else 4
        elif typ == b"IDAT":
            idat.append(d)
        elif typ == b"IEND":
            break
        i += 12 + n
    roh = zlib.decompress(b"".join(idat))
    zeile = w * bpp
    out = bytearray(h * zeile)
    vor = bytearray(zeile)
    p = 0
    for y in range(h):
        f = roh[p]
        z = bytearray(roh[p + 1:p + 1 + zeile])
        p += 1 + zeile
        if f == 1:
            for x in range(bpp, zeile):
                z[x] = (z[x] + z[x - bpp]) & 255
        elif f == 2:
            z = bytearray((a + c) & 255 for a, c in zip(z, vor))
        elif f == 3:
            for x in range(zeile):
                z[x] = (z[x] + ((z[x - bpp] if x >= bpp else 0) + vor[x]) // 2) & 255
        elif f == 4:
            for x in range(zeile):
                a = z[x - bpp] if x >= bpp else 0
                c = vor[x - bpp] if x >= bpp else 0
                bb = vor[x]
                pa, pb, pc = abs(bb - c), abs(a - c), abs(a + bb - 2 * c)
                z[x] = (z[x] + (a if pa <= pb and pa <= pc else bb if pb <= pc else c)) & 255
        elif f != 0:
            raise ValueError("PNG-Filter %d" % f)
        out[y * zeile:(y + 1) * zeile] = z
        vor = z
    return w, h, bpp, out


def _ter_kachel(x, y):
    with _TER_LOCK:
        a = _TER.get((x, y))
    if a is not None:
        return a
    s = "ter%d|%d|%d" % (TZ, x, y)
    roh = cache_get(s, 3650 * 86400)
    if roh is None or len(roh) != 256 * 256 * 4:
        png, _ = hole_cache("hoehenkacheln", "https://s3.amazonaws.com/elevation-tiles-prod/terrarium/%d/%d/%d.png" % (TZ, x, y),
                            3650 * 86400, pruefe=lambda b: b[:4] == b"\x89PNG", timeout=30)
        w, h, bpp, px = png_rgb(png)
        a = array.array("f", (px[i] * 256 + px[i + 1] + px[i + 2] / 256 - 32768 for i in range(0, w * h * bpp, bpp)))
        cache_put(s, a.tobytes())
    else:
        a = array.array("f")
        a.frombytes(roh)
    with _TER_LOCK:
        _TER[(x, y)] = a
        while len(_TER) > 400:
            _TER.pop(next(iter(_TER)))
    return a


def ter_hoehe(lon, lat):
    n = 2 ** TZ * 256
    fx = (lon + 180) / 360 * n - 0.5
    r = math.radians(lat)
    fy = (1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * n - 0.5
    x0, y0 = int(math.floor(fx)), int(math.floor(fy))
    ax, ay = fx - x0, fy - y0
    v = []
    for yy, xx in ((y0, x0), (y0, x0 + 1), (y0 + 1, x0), (y0 + 1, x0 + 1)):
        a = _ter_kachel(xx >> 8, yy >> 8)
        v.append(a[(yy & 255) * 256 + (xx & 255)])
    return (v[0] * (1 - ax) + v[1] * ax) * (1 - ay) + (v[2] * (1 - ax) + v[3] * ax) * ay


def ter_vorladen(s, w, n, e):
    import concurrent.futures as cf

    def kx(lon):
        return int((lon + 180) / 360 * 2 ** TZ)

    def ky(lat):
        r = math.radians(lat)
        return int((1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * 2 ** TZ)
    xy = [(x, y) for x in range(kx(w) - 1, kx(e) + 2) for y in range(ky(n) - 1, ky(s) + 2)]
    with cf.ThreadPoolExecutor(6) as ex:
        list(ex.map(lambda p: _ter_kachel(*p), xy))
    return len(xy)


# ------------------------------------------------------------------ Overpass: drei oeffentliche Server parallel, je Server eine Abfrage zur Zeit
# private.coffee (ohne Ratenlimit laut Betreiber) zuerst, dazu VK Maps und overpass-api.de. Nach Ueberlast wird nur der
# betroffene Server pausiert; die anderen arbeiten weiter. So sinkt die Ladezeit des ersten Aufbaus etwa auf ein Drittel.
OVERPASS = ["https://overpass.private.coffee/api/interpreter", "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
            "https://overpass-api.de/api/interpreter"]
OV_SLOTS = {"overpass.private.coffee": 2, "overpass-api.de": 2}   # overpass-api.de: 2 Slots je IP laut /api/status; Rest 1
OV_PAUSE = {}
OV_STAT = {}


def _overpass_ok(body):
    if body[:1] != b"{":
        return False
    kopf = body[:400].lower() + body[-400:].lower()
    return b'"elements"' in kopf and b"runtime error" not in kopf and b"timed out" not in kopf


def overpass_auf(url, query):
    host = up.urlsplit(url).netloc
    try:
        _, body, _ = hole(url, "POST", up.urlencode({"data": query}).encode(), {"Content-Type": "application/x-www-form-urlencoded"}, timeout=120)
        if _overpass_ok(body):
            OV_PAUSE.pop(host, None)
            OV_STAT[host] = OV_STAT.get(host, 0) + 1
            zaehle("overpass")
            return body
        raise Fehler(502, "unvollständige Antwort")
    except Fehler as e:
        st = min(OV_PAUSE.get(host, (0, 0))[1] + 1, 5)
        if e.code == 429:
            warte = 60 * st                      # Slots belegt: geduldig warten, sonst droht eine Sperre
        elif e.code in (502, 503, 504) or "timed out" in str(e):
            warte = 15 * 2 ** st
        else:
            warte = 120
        OV_PAUSE[host] = (time.time() + warte, st)
        raise


def kacheln_laden(kac, lat, lon, stand):
    """Fehlende Kacheln vom Start nach aussen laden; je Server so viele gleichzeitige Abfragen wie OV_SLOTS erlaubt."""
    import collections
    offen = collections.deque(sorted((k for k in kac if not _kachel_aktuell(*k)),
                                     key=lambda k: hav(lon, lat, (k[1] + 0.5) * KG, (k[0] + 0.5) * KG)))
    gesamt, neu = len(kac), len(offen)
    if not offen:
        return 0
    lk = threading.Lock()
    z = {"fertig": gesamt - neu, "geladen": 0, "aktiv": set(), "aus": set()}
    versuche, fehler, netzfehler, t0 = {}, [], {}, time.time()

    def melden():
        rest = ""
        if z["geladen"] >= 2:
            s_je = (time.time() - t0) / z["geladen"]
            rest = ", noch ca. %d min" % max(1, round(s_je * len(offen) / 60 + 0.4))
        stand(z["fertig"] / gesamt, "Straßennetz: %d von %d Gebieten (%d Server aktiv%s)" % (z["fertig"], gesamt, max(1, len(z["aktiv"])), rest))
    melden()

    def arbeiter(url):
        host = up.urlsplit(url).netloc
        while True:
            with lk:
                if not offen or host in z["aus"]:
                    z["aktiv"].discard(host)
                    return
                bis = OV_PAUSE.get(host, (0, 0))[0]
                t = offen.popleft() if time.time() >= bis else None
            if t is None:
                time.sleep(min(10, max(1, bis - time.time())))
                continue
            try:
                d = kachel_kompakt(overpass_auf(url, kachel_query(*t)))
                schreibe(_kpfad(*t), gzip.compress(json.dumps(d, separators=(",", ":"), ensure_ascii=False).encode(), 6))
                with lk:
                    netzfehler[host] = 0
                    z["aktiv"].add(host)
                    z["fertig"] += 1
                    z["geladen"] += 1
                    melden()
            except Exception as e:
                with lk:
                    versuche[t] = versuche.get(t, 0) + 1
                    if "nicht erreichbar" in str(e) and "timed out" not in str(e):
                        netzfehler[host] = netzfehler.get(host, 0) + 1
                        if netzfehler[host] >= 3:
                            z["aus"].add(host)
                            log("   Overpass %s für diesen Lauf abgeschaltet: %s" % (host, kurz(e, 120)))
                    if versuche[t] < 6:
                        offen.append(t)
                    else:
                        fehler.append("%s: %s" % (host, kurz(e, 80)))
                    if len(z["aus"]) == len(OVERPASS) and offen:
                        fehler.append("kein Overpass-Server erreichbar")
                        offen.clear()
    th = [threading.Thread(target=arbeiter, args=(u,), daemon=True)
          for u in OVERPASS for _ in range(OV_SLOTS.get(up.urlsplit(u).netloc, 1))]
    for x in th:
        x.start()
    for x in th:
        x.join()
    log("   Overpass: %d Kacheln in %.0f s, Server: %s" % (z["geladen"], time.time() - t0, OV_STAT))
    if fehler:
        raise Fehler(502, "%d Gebiete nicht geladen (%s). Erneut starten setzt an dieser Stelle fort; fertige Gebiete bleiben gespeichert."
                     % (len(fehler), "; ".join(dict.fromkeys(fehler[-3:]))))
    return neu


# ------------------------------------------------------------------ Netzkacheln (0,1 x 0,1 Grad, ca. 11 x 7 km), dauerhaft gespeichert
# Kleine Kacheln mit knapp angegebenem timeout/maxsize: Overpass laesst Abfragen nach angemeldetem Bedarf zu und weist
# grosse Abfragen unter Last zuerst ab (504 "too busy"). Kleine Abfragen kommen deutlich zuverlaessiger durch.
KG = 0.1
NETZ_V = 3
HW_FAHR = "trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link|unclassified|residential|living_street|road|cycleway"


def kachel_query(i, k):
    bb = "%.2f,%.2f,%.2f,%.2f" % (i * KG, k * KG, (i + 1) * KG, (k + 1) * KG)
    return ("[out:json][timeout:90][maxsize:67108864];"
            '(way["highway"~"^(%s)$"](%s);way["highway"="service"][!"service"](%s);way["highway"="track"]["tracktype"!~"^grade[45]$"]["surface"!~"^(ground|dirt|earth|grass|sand|mud|soil|woodchips)$"](%s);'
            'way["highway"~"^(path|footway|bridleway|pedestrian)$"]["bicycle"~"^(yes|designated|permissive|official)$"](%s);)->.w;'
            ".w out body qt;.w >;out skel qt;"
            'rel(bw.w)["type"="restriction"];out body qt;'
            'node["natural"~"^(peak|hill|saddle)$"]["name"](%s);out qt;'
            'node["amenity"~"^(cafe|ice_cream|biergarten|drinking_water|fuel)$"](%s);out qt;node["shop"="bakery"](%s);out qt;'
            ) % (HW_FAHR, bb, bb, bb, bb, bb, bb, bb)


def _kpfad(i, k):
    return os.path.join(NETZ, "t%d_%d.json.gz" % (i, k))


def _kachel_aktuell(i, k, max_alter=120):
    p = _kpfad(i, k)
    return os.path.exists(p) and time.time() - os.path.getmtime(p) < max_alter * 86400 and kachel_lesen(i, k) is not None


def kachel_kompakt(body):
    """Overpass-Antwort -> kompakte Kachel. Weg: [id, klasse, sicher, einbahn, rang, name, bruecke, grund, [x0, y0 ...], [[pos, knoten] ...]]."""
    j = json.loads(body)
    pos, roh, verbote, gipfel, poi = {}, [], [], [], []
    for e in j.get("elements", []):
        t = e.get("tags") or {}
        if e["type"] == "node":
            if "lat" in e:
                pos[e["id"]] = (round(e["lon"], 6), round(e["lat"], 6))
            art = t.get("amenity") or ("baeckerei" if t.get("shop") == "bakery" else "")
            if art and "lat" in e:
                poi.append([art, t.get("name", ""), round(e["lon"], 6), round(e["lat"], 6), t.get("opening_hours", "")])
            if t.get("natural") and t.get("name"):
                try:
                    ele = float(str(t.get("ele", "")).replace(",", ".").split()[0])
                except (ValueError, IndexError):
                    ele = None
                gipfel.append([t["name"], round(e["lon"], 6), round(e["lat"], 6), ele])
        elif e["type"] == "way" and len(e.get("nodes", [])) >= 2:
            roh.append(e)
        elif e["type"] == "relation":
            r = t.get("restriction:bicycle") or t.get("restriction", "")
            if "bicycle" in t.get("except", "") or not r:
                continue
            m = {x["role"]: x for x in e.get("members", [])}
            if {"from", "via", "to"} <= set(m) and m["via"]["type"] == "node":
                verbote.append([m["from"]["ref"], m["via"]["ref"], m["to"]["ref"], int(r.startswith("only_"))])
    nutzung = {}
    for e in roh:
        for n in set(e["nodes"]):
            nutzung[n] = nutzung.get(n, 0) + 1
    wege = []
    for e in roh:
        t = e.get("tags") or {}
        ns = [n for n in e["nodes"] if n in pos]
        if len(ns) < 2:
            continue
        kl, sicher, grund = belag(t)
        c = []
        for n in ns:
            c += pos[n]
        kn = [[i, n] for i, n in enumerate(ns) if i == 0 or i == len(ns) - 1 or nutzung[n] > 1 or ns.count(n) > 1]
        wege.append([e["id"], kl, int(sicher), einbahn(t), RANG.get(t.get("highway"), 0), t.get("name") or t.get("ref") or "",
                     int(t.get("bridge", "no") not in ("no", "") or t.get("tunnel", "no") not in ("no", "")), grund, c, kn])
    return {"v": NETZ_V, "stand": time.strftime("%Y-%m-%d"), "wege": wege, "verbote": verbote, "gipfel": gipfel, "poi": poi}


def kachel_lesen(i, k):
    try:
        with gzip.open(_kpfad(i, k), "rt", encoding="utf-8") as f:
            d = json.load(f)
        return d if d.get("v") == NETZ_V else None
    except (OSError, ValueError, EOFError):
        return None


def kacheln_um(lat, lon, radius_km):
    """Nur Kacheln, die den Kreis um den Start beruehren (spart rund ein Fuenftel gegenueber dem Rechteck)."""
    dl = radius_km / 111.2
    dk = radius_km / (111.2 * math.cos(math.radians(lat)))
    out = []
    for i in range(int(math.floor((lat - dl) / KG)), int(math.floor((lat + dl) / KG)) + 1):
        for k in range(int(math.floor((lon - dk) / KG)), int(math.floor((lon + dk) / KG)) + 1):
            ny = min(max(lat, i * KG), (i + 1) * KG)
            nx = min(max(lon, k * KG), (k + 1) * KG)
            if hav(lon, lat, nx, ny) <= radius_km * 1000:
                out.append((i, k))
    return out


# ------------------------------------------------------------------ Graph aus Kacheln
class Netz:
    """Knoten-Kanten-Graph. Knoten sind nur Kreuzungen und Wegenden; jede Kante traegt ihre volle Geometrie."""

    def __init__(self, kacheln):
        self.wege, self.verbote, self.gipfel, poi = {}, [], [], {}
        kn = {}
        for d in kacheln:
            for w in d["wege"]:
                kn.setdefault(w[0], {}).update({p: n for p, n in w[9]})
                if w[0] not in self.wege:
                    self.wege[w[0]] = w[:9]
            self.verbote += d["verbote"]
            self.gipfel += d["gipfel"]
            for p in d.get("poi", []):
                poi[(p[2], p[3])] = p
        self.poi = list(poi.values())
        self.idx, self.lon, self.lat, self.osm = {}, array.array("d"), array.array("d"), array.array("q")
        self.kanten, self.adj = [], {}
        for wid, w in self.wege.items():
            c, punkte = w[8], sorted(kn[wid].items())
            for (p0, n0), (p1, n1) in zip(punkte, punkte[1:]):
                if p1 > p0:
                    self._kante(self._ix(n0, c[2 * p0], c[2 * p0 + 1]), self._ix(n1, c[2 * p1], c[2 * p1 + 1]),
                                array.array("d", c[2 * p0:2 * p1 + 2]), wid)
            w[8] = None

    def _ix(self, n, x, y):
        i = self.idx.get(n)
        if i is None:
            i = self.idx[n] = len(self.lon)
            self.lon.append(x); self.lat.append(y); self.osm.append(n)
        return i

    def _kante(self, u, v, g, wid):
        L = sum(hav(g[k], g[k + 1], g[k + 2], g[k + 3]) for k in range(0, len(g) - 2, 2))
        if L <= 0:
            return
        e = len(self.kanten)
        self.kanten.append([u, v, g, L, wid])
        self.adj.setdefault(u, []).append((e, 0))
        self.adj.setdefault(v, []).append((e, 1))

    def richtung(self, e, ende, nach_innen):
        g = self.kanten[e][2]
        k = len(g) - 2
        ax, ay, bx, by = (g[0], g[1], g[2], g[3]) if ende == 0 else (g[k], g[k + 1], g[k - 2], g[k - 1])
        if not nach_innen:
            ax, ay, bx, by = bx, by, ax, ay
        return math.degrees(math.atan2((bx - ax) * math.cos(math.radians(ay)), by - ay)) % 360

    def ketten(self):
        """Strassenzuege: an jeder Kreuzung hoechstens eine Fortsetzung je Kante (gleicher Name zuerst, sonst die geradeste
        unter 40 Grad). Knoten mit genau zwei Kanten werden immer verbunden (Kehren)."""
        partner = {}
        for n, enden in self.adj.items():
            if len(enden) == 2:
                partner[enden[0]] = enden[1]; partner[enden[1]] = enden[0]
                continue
            paare = []
            for a in range(len(enden)):
                for b in range(a + 1, len(enden)):
                    ea, eb = enden[a], enden[b]
                    if ea[0] == eb[0]:
                        continue
                    rein = self.richtung(ea[0], ea[1], False)
                    raus = self.richtung(eb[0], eb[1], True)
                    knick = abs((raus - rein + 180) % 360 - 180)
                    na, nb = self.wege[self.kanten[ea[0]][4]][5], self.wege[self.kanten[eb[0]][4]][5]
                    if na and na == nb:
                        paare.append((0, knick, ea, eb))
                    elif knick < 40:
                        paare.append((1, knick, ea, eb))
            for _, _, ea, eb in sorted(paare, key=lambda x: (x[0], x[1])):
                if ea not in partner and eb not in partner:
                    partner[ea] = eb; partner[eb] = ea
        gesehen, out = set(), []
        for e0 in range(len(self.kanten)):
            if e0 in gesehen:
                continue
            e, ende, schritte = e0, 0, 0
            while (e, ende) in partner and schritte <= len(self.kanten):
                f, fe = partner[(e, ende)]
                if f == e0:
                    break
                e, ende = f, 1 - fe
                schritte += 1
            kette = []
            while e not in gesehen:
                gesehen.add(e)
                kette.append((e, ende == 0))
                p = partner.get((e, 1 - ende))
                if p is None:
                    break
                e, ende = p
            out.append(kette)
        return out

    def polylinie(self, kette):
        xs, ys, seg = [], [], []
        for e, vor in kette:
            g = self.kanten[e][2]
            n = len(g) // 2
            reihe = range(n) if vor else range(n - 1, -1, -1)
            erst = not xs
            for j, i in enumerate(reihe):
                if j == 0 and not erst:
                    continue
                xs.append(g[2 * i]); ys.append(g[2 * i + 1])
                if j:
                    seg.append(e)
        cum = [0.0]
        for i in range(1, len(xs)):
            cum.append(cum[-1] + hav(xs[i - 1], ys[i - 1], xs[i], ys[i]))
        return xs, ys, cum, seg


# ------------------------------------------------------------------ Anstiege
# Strassenzuege mit dem 23-m-Gelaenderaster abtasten -> grosszuegige Vorauswahl -> jede Vorauswahl mit DGM1 im 10-m-Takt
# neu vermessen -> endgueltige Erkennung, Belag, Einbahnpruefung, Name -> Anschluesse zusammenfuegen.
AN_V = 3
CFG_AN = {"len": 400, "avg": 3.0, "gain": 15, "k_len": 150, "k_avg": 6.0, "k_gain": 10}
VORWAHL = {"len": 250, "avg": 2.0, "gain": 8, "k_len": 100, "k_avg": 4.0, "k_gain": 6, "verlust": 20}


def glatt(e, w):
    n, out, s = len(e), [], [0.0]
    for v in e:
        s.append(s[-1] + v)
    for i in range(n):
        a, b = max(0, i - w), min(n, i + w + 1)
        out.append((s[b] - s[a]) / (b - a))
    return out


def bereinige(e, schritt, maske=None, w=2):
    e = list(e)
    n = len(e)
    if maske and any(maske):
        i = 0
        while i < n:
            if maske[i]:
                j = i
                while j < n and maske[j]:
                    j += 1
                a, b = i - 1, j
                for k in range(i, j):
                    if a >= 0 and b < n:
                        e[k] = e[a] + (e[b] - e[a]) * (k - a) / (b - a)
                    elif a >= 0:
                        e[k] = e[a]
                    elif b < n:
                        e[k] = e[b]
                i = j
            else:
                i += 1
    lim = 0.3 * schritt
    for i in range(n - 1):
        if abs(e[i + 1] - e[i]) > lim:
            a, b = max(0, i - 3), min(n - 1, i + 4)
            for k in range(a + 1, b):
                e[k] = e[a] + (e[b] - e[a]) * (k - a) / (b - a)
    return glatt(e, w)


def erkenne(e, schritt, cfg):
    """Anstiege in einer Hoehenreihe. Abbruch erst bei mehr als max(10 m, 15 % des bisherigen Gewinns, hoechstens 25 m)
    Hoehenverlust oder 500 m mit weniger als 1 % Gewinn ohne neuen Hoechstpunkt."""
    n = len(e)
    tw, win, pw = max(1, round(40 / schritt)), max(1, round(100 / schritt)), max(2, round(500 / schritt))
    res, i = [], 0
    while i < n - 1:
        if e[i + 1] <= e[i]:
            i += 1
            continue
        top, topE, j = i, e[i], i + 1
        while j < n:
            if e[j] > topE + 0.2:
                topE, top = e[j], j
            elif topE - e[j] > max(cfg.get("verlust", 10), min(25, 0.15 * (topE - e[i]))):
                break
            if j - i > pw and e[j] - e[j - pw] < 5 and (j - top) * schritt >= 400:
                break
            j += 1
        a, b = i, top
        while b - a > tw and (e[a + tw] - e[a]) / (tw * schritt) < 0.02:
            a += 1
        while b - a > tw and (e[b] - e[b - tw]) / (tw * schritt) < 0.02:
            b -= 1
        L, G = (b - a) * schritt, e[b] - e[a]
        if L > 0:
            avg = G / L * 100
            lang = L >= cfg["len"] and avg >= cfg["avg"] and G >= cfg["gain"]
            kurz_ = L >= cfg["k_len"] and avg >= cfg["k_avg"] and G >= cfg["k_gain"]
            if lang or kurz_:
                m100 = avg if b - a <= win else max((e[k + win] - e[k]) / (win * schritt) * 100 for k in range(a, b - win + 1))
                res.append({"i0": a, "i1": b, "len": L, "gain": G, "avg": avg, "max100": m100, "kurz": not lang})
        i = max(top, i) + 1
    return res


def kategorie(c):
    if c["gain"] >= 100 or c["avg"] >= 9 or c["max100"] >= 12:
        return "schwer"
    if c["gain"] >= 40 or c["avg"] >= 6:
        return "mittel"
    return "leicht"


def _abtasten(xs, ys, cum, d0, d1, schritt):
    out, k, n = [], 0, len(xs) - 1
    d = d0
    while d <= d1 + 1e-6:
        while k < n - 1 and cum[k + 1] < d:
            k += 1
        f = 0.0 if cum[k + 1] == cum[k] else min(1.0, max(0.0, (d - cum[k]) / (cum[k + 1] - cum[k])))
        out.append((xs[k] + (xs[k + 1] - xs[k]) * f, ys[k] + (ys[k + 1] - ys[k]) * f, k))
        d += schritt
    return out


def _linie(xs, ys, cum, d0, d1):
    def punkt(d):
        k = max(0, min(len(cum) - 2, bisect.bisect_left(cum, d) - 1))
        f = 0.0 if cum[k + 1] == cum[k] else min(1.0, max(0.0, (d - cum[k]) / (cum[k + 1] - cum[k])))
        return [round(xs[k] + (xs[k + 1] - xs[k]) * f, 6), round(ys[k] + (ys[k + 1] - ys[k]) * f, 6)]
    out = [punkt(d0)]
    for i in range(bisect.bisect_right(cum, d0), bisect.bisect_left(cum, d1)):
        out.append([round(xs[i], 6), round(ys[i], 6)])
    out.append(punkt(d1))
    return out


def _belag_anteile(netz, seg, kette_vor, ab, schritt, vorwaerts):
    lang, unsicher, falsch, gruende = {}, 0, False, {}
    for _, _, k in ab:
        e = seg[k]
        w = netz.wege[netz.kanten[e][4]]
        lang[w[1]] = lang.get(w[1], 0) + schritt
        if not w[2]:
            unsicher += schritt
        gruende[w[7]] = gruende.get(w[7], 0) + schritt
        richtung_weg = kette_vor[e] == vorwaerts
        if (w[3] == 1 and not richtung_weg) or (w[3] == -1 and richtung_weg):
            falsch = True
    ges = sum(lang.values()) or 1
    kl = max((k for k, v in lang.items() if v > 30 or v / ges > 0.03), default=max(lang) if lang else 3)
    return kl, {str(k): round(v / ges, 3) for k, v in sorted(lang.items())}, round(unsicher / ges, 3), falsch, \
        max(gruende, key=gruende.get) if gruende else ""


def _name(netz, seg, ab, top):
    namen = {}
    for _, _, k in ab:
        n = netz.wege[netz.kanten[seg[k]][4]][5]
        if n:
            namen[n] = namen.get(n, 0) + 1
    if namen:
        return max(namen, key=namen.get)
    best = min(((hav(top[0], top[1], g[1], g[2]), g[0]) for g in netz.gipfel), default=(1e9, ""))
    return "Anstieg zum " + best[1] if best[0] < 1500 else ""


def anstiege_berechnen(netz, fortschritt=lambda f, t: None, cfg=CFG_AN, nur=None, prot=None):
    ketten = netz.ketten()
    roh, nk = [], len(ketten)
    for ki, kette in enumerate(ketten):
        if nur is not None and ki not in nur:
            continue
        if ki % 500 == 0:
            fortschritt(ki / max(1, nk) * 0.5, "Anstiege: Vorauswahl %d/%d Straßenzüge" % (ki, nk))
        xs, ys, cum, seg = netz.polylinie(kette)
        L = cum[-1]
        if L < 100 or all(netz.wege[netz.kanten[e][4]][1] == K_NEIN for e, _ in kette):
            continue
        ab = _abtasten(xs, ys, cum, 0, L, 20)
        try:
            e = [ter_hoehe(x, y) for x, y, _ in ab]
        except Fehler:
            continue
        maske = [netz.wege[netz.kanten[seg[k]][4]][6] for _, _, k in ab]
        e = bereinige(e, 20, maske, w=3)
        for vorw in (True, False):
            ee = e if vorw else e[::-1]
            n = len(ee)
            for c in erkenne(ee, 20, VORWAHL):
                d0, d1 = (c["i0"] * 20, c["i1"] * 20) if vorw else ((n - 1 - c["i1"]) * 20, (n - 1 - c["i0"]) * 20)
                roh.append((ki, vorw, d0, d1))
                if prot is not None:
                    prot.append("Vorauswahl Straßenzug %d (%s): %d–%d m, %.0f hm im 23-m-Raster" % (ki, "vorwärts" if vorw else "rückwärts", d0, d1, c["gain"]))
    roh.sort()
    zus = []
    for r in roh:
        if zus and zus[-1][:2] == r[:2] and r[2] - 300 <= zus[-1][3]:
            zus[-1] = (r[0], r[1], zus[-1][2], max(zus[-1][3], r[3]))
        else:
            zus.append(r)
    roh = zus
    fortschritt(0.5, "Anstiege: %d Kandidaten, Feinvermessung mit DGM1 …" % len(roh))
    # DGM1-Abfragen sind netzgebunden: in 6 Threads vorziehen, die Auswertung danach laeuft sequenziell.
    import concurrent.futures as cf

    def vermessen(r):
        ki, vorw, d0, d1 = r
        xs, ys, cum, seg = netz.polylinie(ketten[ki])
        a, b = max(0.0, d0 - 250), min(cum[-1], d1 + 250)
        ab = _abtasten(xs, ys, cum, a, b, 10)
        ds = [a + i * 10 for i in range(len(ab))]
        if not vorw:
            ab, ds = ab[::-1], ds[::-1]
        quellen = set()
        try:
            h = dgm_hoehen([[x, y] for x, y, _ in ab], quellen)
        except Exception as ex:
            log("   DGM: %s" % kurz(ex))
            h = [None] * len(ab)
        return xs, ys, cum, seg, ab, ds, h, quellen
    ergebnis, fertig = [], 0
    with cf.ThreadPoolExecutor(6) as pool:
        for (ki, vorw, d0, d1), (xs, ys, cum, seg, ab, ds, h, quellen) in zip(roh, pool.map(vermessen, roh)):
            fertig += 1
            if fertig % 10 == 0:
                fortschritt(0.5 + 0.45 * fertig / max(1, len(roh)), "Anstiege: Feinvermessung %d/%d" % (fertig, len(roh)))
            kette = ketten[ki]
            fehlt = sum(1 for v in h if v is None)
            try:
                h = [v if v is not None else ter_hoehe(x, y) for v, (x, y, _) in zip(h, ab)]
            except Fehler:
                continue
            maske = [netz.wege[netz.kanten[seg[k]][4]][6] for _, _, k in ab]
            h = bereinige(h, 10, maske)
            kv = {e: v for e, v in kette}
            treffer = erkenne(h, 10, cfg)
            if prot is not None:
                prot.append("Feinvermessung Straßenzug %d (%s): Höhen %s, %d von %d Punkten ohne DGM1, Spanne %.0f–%.0f m, %d Anstieg(e)" % (
                    ki, "vorwärts" if vorw else "rückwärts", "/".join(sorted(quellen)) or ("nur Geländeraster" if fehlt else "DGM"), fehlt, len(h), min(h), max(h), len(treffer)))
            for c in treffer:
                teil = ab[c["i0"]:c["i1"] + 1]
                kl, anteile, unsicher, falsch, grund = _belag_anteile(netz, seg, kv, teil, 10, vorw)
                if prot is not None:
                    prot.append("  Anstieg %.0f m, %.1f %%, %.0f hm, Belagklasse %d (%s)%s" % (c["len"], c["avg"], c["gain"], kl, grund,
                                ", verworfen: gegen Einbahnstraße" if falsch else ", verworfen: Belag ungeeignet" if kl == K_NEIN else ""))
                if falsch or kl == K_NEIN:
                    continue
                da, db = min(ds[c["i0"]], ds[c["i1"]]), max(ds[c["i0"]], ds[c["i1"]])
                linie = _linie(xs, ys, cum, da, db)
                if not vorw:
                    linie = linie[::-1]
                kk = []
                for _, _, k in teil:
                    e = seg[k]
                    u, v, _, _, wid = netz.kanten[e]
                    x = [netz.osm[u], netz.osm[v], wid] if kv[e] == vorw else [netz.osm[v], netz.osm[u], wid]
                    if not kk or kk[-1] != x:
                        kk.append(x)
                c.update(kl=kl, belag=anteile, unsicher=unsicher, grund=grund, linie=linie, kanten=kk,
                         e=[round(v, 1) for v in h[c["i0"]:c["i1"] + 1]], schritt=10,
                         quelle="DGM1 " + "/".join(sorted(quellen)) if quellen and fehlt < len(h) * 0.2 else "Geländeraster 30 m")
                c["name"] = _name(netz, seg, teil, linie[-1])
                ergebnis.append(c)
    ergebnis = _zusammenfuegen(ergebnis, cfg)
    fortschritt(0.96, "Anstiege: getrennte Teile prüfen …")
    ergebnis = _luecken_schliessen(ergebnis, netz, cfg)
    for c in ergebnis:
        for k in ("i0", "i1"):
            c.pop(k, None)
        c["len"], c["gain"] = round(c["len"]), round(c["gain"], 1)
        c["avg"], c["max100"] = round(c["avg"], 1), round(c["max100"], 1)
        c["cat"] = kategorie(c)
        c["id"] = "a" + hashlib.sha1(("%.5f,%.5f,%.5f,%.5f" % tuple(c["linie"][0] + c["linie"][-1])).encode()).hexdigest()[:10]
    fortschritt(1.0, "%d Anstiege erkannt" % len(ergebnis))
    return ergebnis


def _zusammenfuegen(liste, cfg):
    nach_start = {}
    for i, c in enumerate(liste):
        nach_start.setdefault((round(c["linie"][0][0], 3), round(c["linie"][0][1], 3)), []).append(i)
    folge = {}
    for i, c in enumerate(liste):
        x, y = c["linie"][-1]
        best = None
        for dx in (-0.001, 0, 0.001):
            for dy in (-0.001, 0, 0.001):
                for j in nach_start.get((round(x + dx, 3), round(y + dy, 3)), []):
                    d = liste[j]
                    if j != i and hav(x, y, *d["linie"][0]) <= 25 and abs(d["e"][0] - c["e"][-1]) < 8 \
                            and hav(*c["linie"][0], *d["linie"][-1]) > 50:
                        if best is None or d["gain"] > liste[best]["gain"]:
                            best = j
        if best is not None:
            folge[i] = best
    ziel = {}
    for i, j in folge.items():
        if j not in ziel or liste[i]["gain"] > liste[ziel[j]]["gain"]:
            ziel[j] = i
    folge = {i: j for j, i in ziel.items()}
    benutzt, out = set(), []
    for i in range(len(liste)):
        if i in benutzt or i in ziel:
            continue
        kette = [i]
        while kette[-1] in folge and folge[kette[-1]] not in benutzt and folge[kette[-1]] not in kette:
            kette.append(folge[kette[-1]])
        benutzt.update(kette)
        out.append(_verbinden([liste[k] for k in kette], cfg))
    for i in range(len(liste)):
        if i not in benutzt:
            out.append(liste[i])
    return out


def _verbinden(teile, cfg):
    if len(teile) == 1:
        return teile[0]
    c = dict(teile[0])
    e, linie, kk, ges, uns = list(c["e"]), list(c["linie"]), list(c["kanten"]), {}, 0.0
    for d in teile[1:]:
        e += [v - d["e"][0] + e[-1] for v in d["e"][1:]]
        linie += d["linie"][1:]
        kk += [k for i, k in enumerate(d["kanten"]) if not (i == 0 and kk and kk[-1] == k)]
    L = (len(e) - 1) * 10
    for d in teile:
        for k, v in d["belag"].items():
            ges[k] = ges.get(k, 0) + v * d["len"]
        uns += d["unsicher"] * d["len"]
    summe = sum(d["len"] for d in teile) or 1
    c.update(e=e, linie=linie, kanten=kk, len=L, gain=e[-1] - e[0], kl=max(d["kl"] for d in teile),
             belag={k: round(v / summe, 3) for k, v in ges.items()}, unsicher=round(uns / summe, 3),
             name=max(teile, key=lambda d: d["len"] if d["name"] else -1)["name"])
    c["avg"] = c["gain"] / max(1, L) * 100
    c["max100"] = max([e[k + 10] - e[k] for k in range(len(e) - 10)] or [c["avg"]])   # Meter je 100 m = Prozent
    c["kurz"] = not (L >= cfg["len"] and c["avg"] >= cfg["avg"] and c["gain"] >= cfg["gain"])
    return c


def _kanten_geo(netz, a, b, wid):
    """Geometrie der Kante osm a -> osm b (Weg wid) als [[lon, lat], ...] in dieser Richtung, sonst None."""
    ia, ib = netz.idx.get(a), netz.idx.get(b)
    for e, ende in netz.adj.get(ia, ()):
        u, v, g, _, w = netz.kanten[e]
        if w == wid and {u, v} == {ia, ib}:
            pts = [[g[k], g[k + 1]] for k in range(0, len(g), 2)]
            return pts if u == ia else pts[::-1]
    return None


def _naechster_idx(pts, p):
    return min(range(len(pts)), key=lambda i: (pts[i][0] - p[0]) ** 2 + ((pts[i][1] - p[1]) * 1.6) ** 2)


def _netzweg(netz, a, b, grenze=400.0):
    """Kuerzester Weg (Dijkstra, hoechstens grenze m) zwischen Netzknoten a und b -> [(kante, von_u), ...] oder None."""
    import heapq
    if a == b:
        return []
    dist, vor, q = {a: 0.0}, {}, [(0.0, a)]
    while q:
        d, x = heapq.heappop(q)
        if x == b:
            weg = []
            while x != a:
                e, y = vor[x]
                weg.append((e, netz.kanten[e][0] == y))
                x = y
            return weg[::-1]
        if d > dist.get(x, 1e18) or d > grenze:
            continue
        for e, ende in netz.adj.get(x, ()):
            u, v, _, L, wid = netz.kanten[e]
            if netz.wege[wid][1] == K_NEIN:
                continue
            y = v if ende == 0 else u
            nd = d + L
            if nd < dist.get(y, 1e18) and nd <= grenze:
                dist[y], vor[y] = nd, (e, x)
                heapq.heappush(q, (nd, y))
    return None


def _luecke(netz, c, d):
    """Strassengenaue Verbindung vom Ende von c zum Anfang von d -> (punkte, kanten) oder None."""
    k1, k2 = c["kanten"][-1], d["kanten"][0]
    if k1 == k2:                                                   # beide Teile auf derselben Kante
        g = _kanten_geo(netz, *k1)
        if not g:
            return None
        i, j = _naechster_idx(g, c["linie"][-1]), _naechster_idx(g, d["linie"][0])
        return (g[i + 1:j] if j > i else None), []
    g1, g2 = _kanten_geo(netz, *k1), _kanten_geo(netz, *k2)
    if not g1 or not g2:
        return None
    a, b = netz.idx.get(k1[1]), netz.idx.get(k2[0])
    if a is None or b is None:
        return None
    weg = _netzweg(netz, a, b)
    if weg is None:
        return None
    pts = g1[_naechster_idx(g1, c["linie"][-1]) + 1:]
    kk = []
    for e, vor in weg:
        u, v, g, _, wid = netz.kanten[e]
        q = [[g[k], g[k + 1]] for k in range(0, len(g), 2)]
        pts += (q if vor else q[::-1])[1:]
        kk.append([netz.osm[u], netz.osm[v], wid] if vor else [netz.osm[v], netz.osm[u], wid])
    pts += g2[1:_naechster_idx(g2, d["linie"][0])]
    if any(k in c["kanten"] or k in d["kanten"] for k in kk):       # keine Schleife ueber die eigenen Kanten
        return None
    return pts, kk


def _abtasten_pts(pts, schritt=10.0):
    cum = [0.0]
    for a, b in zip(pts, pts[1:]):
        cum.append(cum[-1] + hav(a[0], a[1], b[0], b[1]))
    if cum[-1] < schritt:
        return [], cum[-1]
    xs, ys = [p[0] for p in pts], [p[1] for p in pts]
    return [[x, y] for x, y, _ in _abtasten(xs, ys, cum, schritt, cum[-1] - schritt / 2, schritt)], cum[-1]


def _luecken_schliessen(liste, netz, cfg=CFG_AN, hoehen=None):
    """Anstiegsteile, die an Kreuzungen, Kehren oder flachen Stuecken getrennt wurden, strassengenau verbinden, wenn das
    Gesamtprofil nach denselben Regeln weiterhin ein durchgehender Anstieg ist (Abstand Ende/Anfang hoechstens 350 m)."""
    hoehen = hoehen or (lambda pts: dgm_hoehen(pts))
    zellen = {}
    for i, c in enumerate(liste):
        zellen.setdefault((round(c["linie"][0][0] / 0.005), round(c["linie"][0][1] / 0.003)), []).append(i)
    paare = []
    for i, c in enumerate(liste):
        if not c.get("kanten"):
            continue
        x, y = c["linie"][-1]
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for j in zellen.get((round(x / 0.005) + dx, round(y / 0.003) + dy), []):
                    d = liste[j]
                    if j == i or not d.get("kanten") or hav(x, y, *d["linie"][0]) > 350 or d["e"][0] < c["e"][-1] - 15:
                        continue
                    if hav(*c["linie"][0], *d["linie"][-1]) <= hav(*c["linie"][0], x, y):   # muss vom Start wegfuehren
                        continue
                    paare.append((-(c["gain"] + d["gain"]), i, j))
    paare.sort()
    frei_ende, frei_anf, ersetzt = set(range(len(liste))), set(range(len(liste))), {}
    for _, i, j in paare:
        while i in ersetzt:
            i = ersetzt[i]
        if i == j or i not in frei_ende or j not in frei_anf:
            continue
        c, d = liste[i], liste[j]
        l = _luecke(netz, c, d)
        if l is None:
            continue
        pts, kk = l
        roh = [c["linie"][-1]] + (pts or []) + [d["linie"][0]]
        ab, laenge = _abtasten_pts(roh)
        if laenge > 450:
            continue
        try:
            h = hoehen(ab) if ab else []
            h = [v if v is not None else ter_hoehe(*p) for v, p in zip(h, ab)]
        except Exception:
            continue
        e = list(c["e"]) + glatt(h, 1) + list(d["e"]) if h else list(c["e"]) + list(d["e"])
        treffer = [x for x in erkenne(e, 10, cfg) if x["i0"] <= len(c["e"]) // 2 and x["i1"] >= len(e) - 1 - len(d["e"]) // 2]
        if not treffer:
            continue
        L = (len(e) - 1) * 10
        neu = dict(c)
        teile = [c, d]
        ges, uns = {}, 0.0
        for t in teile:
            for k, v in t["belag"].items():
                ges[k] = ges.get(k, 0) + v * t["len"]
            uns += t["unsicher"] * t["len"]
        sm = sum(t["len"] for t in teile) or 1
        neu.update(e=[round(v, 1) for v in e], linie=c["linie"] + [[round(p[0], 6), round(p[1], 6)] for p in (pts or [])] + d["linie"],
                   kanten=c["kanten"] + kk + [k for n_, k in enumerate(d["kanten"]) if not (n_ == 0 and k == c["kanten"][-1])],
                   len=L, gain=e[-1] - e[0], kl=max(c["kl"], d["kl"], max((netz.wege[k[2]][1] for k in kk), default=0)),
                   belag={k: round(v / sm, 3) for k, v in ges.items()}, unsicher=round(uns / sm, 3),
                   name=c["name"] if c["name"] and (c["len"] >= d["len"] or not d["name"]) else d["name"] or c["name"])
        neu["avg"] = neu["gain"] / max(1, L) * 100
        neu["max100"] = max([(e[k + 10] - e[k]) for k in range(len(e) - 10)] or [neu["avg"]])   # Meter je 100 m = Prozent
        neu["kurz"] = not (L >= cfg["len"] and neu["avg"] >= cfg["avg"] and neu["gain"] >= cfg["gain"])
        liste[i] = neu
        frei_anf.discard(j); frei_ende.discard(i)
        if j in frei_ende:                                    # Kette fortsetzen: Ende von d gehoert jetzt zu i
            frei_ende.add(i)
        ersetzt[j] = i
        liste[j] = None
    out = [c for c in liste if c is not None]
    for c in out:
        c["len"], c["gain"] = round(c["len"]), round(c["gain"], 1)
        c["avg"], c["max100"] = round(c["avg"], 1), round(c["max100"], 1)
        c["cat"] = kategorie(c)
        c["id"] = "a" + hashlib.sha1(("%.5f,%.5f,%.5f,%.5f" % tuple(c["linie"][0] + c["linie"][-1])).encode()).hexdigest()[:10]
    return out


# ------------------------------------------------------------------ Hoehendaten DGM1 (Niedersachsen LGLN CC BY 4.0, NRW dl-de/zero-2-0)
import math as _m
import struct as _st
import zlib as _zl
import array as _arr
import itertools as _it
import sys as _sys

DGM_STAC = "https://dgm.stac.lgln.niedersachsen.de"
DGM_WCS = "https://www.wcs.nrw.de/geobasis/wcs_nw_dgm"
DGM_SRC = {}


def _wcs_url(e0, n0):
    return DGM_WCS + "?VERSION=2.0.1&SERVICE=WCS&REQUEST=GetCoverage&COVERAGEID=nw_dgm&FORMAT=image/tiff" \
        "&SUBSET=x(%d,%d)&SUBSET=y(%d,%d)&SCALEFACTOR=0.5&SUBSETTINGCRS=EPSG:25832" % (e0 * 1000, e0 * 1000 + 1000, n0 * 1000, n0 * 1000 + 1000)


DGM_LOCK = threading.Lock()
DGM_HDR = {}
DGM_BLK = {}
DGM_ITEMS = {}
DGM_STAT = {"ok": 0, "leer": 0, "fehler": "", "quelle": ""}


def utm32(lon, lat):
    a, f = 6378137.0, 1 / 298.257222101
    n = f / (2 - f); A = a / (1 + n) * (1 + n * n / 4 + n ** 4 / 64)
    al = [n / 2 - 2 * n * n / 3 + 5 * n ** 3 / 16, 13 * n * n / 48 - 3 * n ** 3 / 5, 61 * n ** 3 / 240]
    phi, lam = _m.radians(lat), _m.radians(lon - 9.0)
    e = _m.sqrt(f * (2 - f))
    t = _m.sinh(_m.atanh(_m.sin(phi)) - e * _m.atanh(e * _m.sin(phi)))
    xi, eta = _m.atan2(t, _m.cos(lam)), _m.atanh(_m.sin(lam) / _m.sqrt(1 + t * t))
    E = 500000 + 0.9996 * A * (eta + sum(al[j] * _m.cos(2 * (j + 1) * xi) * _m.sinh(2 * (j + 1) * eta) for j in range(3)))
    N = 0.9996 * A * (xi + sum(al[j] * _m.sin(2 * (j + 1) * xi) * _m.cosh(2 * (j + 1) * eta) for j in range(3)))
    return E, N


DGM_RAW = {}


def _wcs_bytes(url):
    b = DGM_RAW.pop(url, None)
    if b is None:
        st, b, typ = hole(url, timeout=60)
        if b[:2] not in (b"II", b"MM"):
            raise Fehler(502, "WCS NRW lieferte kein TIFF: %s" % kurz(b[:200], 120))
    DGM_RAW[url] = b
    while len(DGM_RAW) > 48:
        DGM_RAW.pop(next(iter(DGM_RAW)))
    return b


def _range(url, start, length, merken=True):
    if DGM_WCS in url:
        return _wcs_bytes(url)[start:start + length]
    k = "dgmr|%s|%d|%d" % (url, start, length)
    if merken:
        alt = cache_get(k, 3650 * 86400)
        if alt is not None:
            return alt
    st, body, _ = hole(url, kopf={"Range": "bytes=%d-%d" % (start, start + length - 1)}, timeout=40)
    if st == 200 and start > 0:
        body = body[start:start + length]
    elif st == 200:
        body = body[:length]
    if merken:
        cache_put(k, body)
    return body


def _lzw(data):
    out = bytearray(); tab = [bytes([i]) for i in range(256)] + [b"", b""]
    bits, pos, nbits, prev = 9, 0, len(data) * 8, None
    while pos + bits <= nbits:
        by = pos >> 3; chunk = int.from_bytes(data[by:by + 3].ljust(3, b"\0"), "big")
        code = (chunk >> (24 - (pos & 7) - bits)) & ((1 << bits) - 1); pos += bits
        if code == 256:
            tab = tab[:258]; bits = 9; prev = None; continue
        if code == 257:
            break
        if prev is None:
            ent = tab[code]; out += ent; prev = ent; continue
        ent = tab[code] if code < len(tab) else prev + prev[:1]
        out += ent; tab.append(prev + ent[:1]); prev = ent
        if len(tab) + 1 >= (1 << bits) and bits < 12:
            bits += 1
    return bytes(out)


DGM_ZIEL_M = 2.0


def _cog_header(url):
    h = DGM_HDR.get(url)
    if h:
        return h
    k = "dgmh2|" + url
    alt = None if DGM_WCS in url else cache_get(k, 3650 * 86400)
    if alt is not None:
        h = json.loads(alt); DGM_HDR[url] = h; return h
    buf = _range(url, 0, 65536, merken=False)
    bo = "<" if buf[:2] == b"II" else ">"
    big = _st.unpack(bo + "H", buf[2:4])[0] == 43

    def rd(off, n):
        nonlocal buf
        if off + n > len(buf):
            buf = buf + _range(url, len(buf), max(off + n - len(buf), 262144), merken=False)
        return buf[off:off + n]
    TS = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 11: 4, 12: 8, 16: 8, 17: 8}
    FM = {1: "B", 2: "s", 3: "H", 4: "I", 11: "f", 12: "d", 16: "Q", 17: "q"}

    def ifd(off):
        cnt = _st.unpack(bo + ("Q" if big else "H"), rd(off, 8 if big else 2))[0]
        es, p0 = (20, off + 8) if big else (12, off + 2)
        tags = {}
        for i in range(cnt):
            e = rd(p0 + i * es, es)
            tag, typ = _st.unpack(bo + "HH", e[:4])
            n = _st.unpack(bo + ("Q" if big else "I"), e[4:12] if big else e[4:8])[0]
            size = TS.get(typ, 1) * n
            inl = 8 if big else 4
            raw = (e[12:12 + size] if big else e[8:8 + size]) if size <= inl else rd(_st.unpack(bo + ("Q" if big else "I"), e[12:20] if big else e[8:12])[0], size)
            if typ == 2:
                tags[tag] = raw.decode("latin-1").rstrip("\0")
            elif typ in FM:
                tags[tag] = list(_st.unpack(bo + FM[typ] * n, raw[:TS[typ] * n]))
        nxt = _st.unpack(bo + ("Q" if big else "I"), rd(p0 + cnt * es, 8 if big else 4))[0]
        return tags, nxt

    def lese(tags):
        g = lambda t, d=None: (tags.get(t) or [d])[0] if isinstance(tags.get(t), list) else tags.get(t, d)
        x = {"bo": bo, "w": g(256), "h": g(257), "bps": g(258, 32), "comp": g(259, 1), "pred": g(317, 1), "sf": g(339, 3),
             "tw": g(322), "th": g(323), "off": tags.get(324) or tags.get(273), "cnt": tags.get(325) or tags.get(279), "rps": g(278)}
        if not x["tw"]:
            x["tw"], x["th"] = x["w"], x["rps"] or x["h"]
        return x
    t0, nxt = ifd(_st.unpack(bo + "Q", rd(8, 8))[0] if big else _st.unpack(bo + "I", rd(4, 4))[0])
    h = lese(t0)
    h.update({"sx": t0[33550][0], "sy": t0[33550][1], "x0": t0[33922][3] - t0[33922][0] * t0[33550][0], "y0": t0[33922][4] + t0[33922][1] * t0[33550][1],
              "nd": float(t0[42113]) if 42113 in t0 and str(t0[42113]).strip() not in ("", "nan") else -9999.0})
    W, sx, sy, n = h["w"], h["sx"], h["sy"], 0
    while nxt and n < 8:
        n += 1
        tt, nxt = ifd(nxt)
        if (tt.get(254) or [0])[0] & 4:
            continue
        o = lese(tt)
        f = W / float(o["w"])
        if sx * f <= DGM_ZIEL_M * 1.01 and o["off"] and o["cnt"]:
            o.update({"sx": sx * f, "sy": sy * h["h"] / float(o["h"]), "x0": h["x0"], "y0": h["y0"], "nd": h["nd"]})
            h = o
    if h["comp"] not in (1, 5, 8, 32946):
        raise Fehler(502, "DGM-Kompression %s wird nicht unterstuetzt" % h["comp"])
    DGM_HDR[url] = h
    if DGM_WCS not in url:
        cache_put(k, json.dumps(h).encode())
    return h


def _cog_block(url, h, idx):
    kk = (url, h["w"], idx)
    if kk in DGM_BLK:
        v = DGM_BLK.pop(kk); DGM_BLK[kk] = v; return v
    raw = _range(url, h["off"][idx], h["cnt"][idx], merken=DGM_WCS not in url)
    c = h["comp"]
    data = _lzw(raw) if c == 5 else _zl.decompress(raw) if c in (8, 32946) else raw
    tw, th, bpp = h["tw"], h["th"], h["bps"] // 8
    rowb = tw * bpp
    data = bytearray(data[:rowb * th].ljust(rowb * th, b"\0"))
    fmt = {(3, 4): "f", (3, 8): "d", (1, 2): "H", (2, 2): "h", (1, 4): "I", (2, 4): "i"}[(h["sf"], bpp)]
    vals = _arr.array(fmt)
    if h["pred"] == 3:
        out = bytearray(rowb * th)
        for r in range(th):
            row = bytes(_it.accumulate(data[r * rowb:(r + 1) * rowb], lambda a, b: (a + b) & 255))
            blk = bytearray(rowb)
            for j in range(bpp):
                blk[j::bpp] = row[j * tw:(j + 1) * tw]
            out[r * rowb:(r + 1) * rowb] = blk
        vals.frombytes(bytes(out))
        if _sys.byteorder == "little":
            vals.byteswap()
    else:
        vals.frombytes(bytes(data))
        if (h["bo"] == "<") != (_sys.byteorder == "little"):
            vals.byteswap()
        if h["pred"] == 2 and h["sf"] != 3:
            for r in range(th):
                for x in range(1, tw):
                    vals[r * tw + x] += vals[r * tw + x - 1]
    DGM_BLK[kk] = vals
    while len(DGM_BLK) > 96:
        DGM_BLK.pop(next(iter(DGM_BLK)))
    return vals


def _cog_value(url, h, E, N):
    fx = (E - h["x0"]) / h["sx"] - 0.5; fy = (h["y0"] - N) / h["sy"] - 0.5
    x0, y0 = int(_m.floor(fx)), int(_m.floor(fy)); ax, ay = fx - x0, fy - y0
    tpr = (h["w"] + h["tw"] - 1) // h["tw"]
    out = []
    for yy, xx in ((y0, x0), (y0, x0 + 1), (y0 + 1, x0), (y0 + 1, x0 + 1)):
        xx = min(max(xx, 0), h["w"] - 1); yy = min(max(yy, 0), h["h"] - 1)
        idx = (yy // h["th"]) * tpr + xx // h["tw"]
        v = _cog_block(url, h, idx)[(yy % h["th"]) * h["tw"] + xx % h["tw"]]
        if v is None or v == h["nd"] or v < -500 or v != v:
            return None
        out.append(v)
    return (out[0] * (1 - ax) + out[1] * ax) * (1 - ay) + (out[2] * (1 - ax) + out[3] * ax) * ay


def _stac_urls(lon, lat):
    bb = "%.4f,%.4f,%.4f,%.4f" % (lon - 0.008, lat - 0.006, lon + 0.008, lat + 0.006)
    try:
        body, _ = hole_cache("dgm_stac", DGM_STAC + "/search?" + up.urlencode({"collections": "dgm1", "bbox": bb, "limit": 50}), 180 * 86400,
                             schluessel="dgmstac|" + bb, pruefe=lambda b: b[:1] == b"{", timeout=30)
    except Fehler:
        body, _ = hole_cache("dgm_stac", DGM_STAC + "/collections/dgm1/items?" + up.urlencode({"bbox": bb, "limit": 50}), 180 * 86400,
                             schluessel="dgmstac2|" + bb, pruefe=lambda b: b[:1] == b"{", timeout=30)
    j = json.loads(body)
    res = []
    for f in j.get("features", []):
        assets = f.get("assets") or {}
        best = None
        for k, a in assets.items():
            href, typ = a.get("href", ""), (a.get("type") or "").lower()
            if href.lower().split("?")[0].endswith((".tif", ".tiff")) or "tiff" in typ:
                score = ("cloud-optimized" in typ) * 2 + ("dgm" in href.lower()) + (k.lower() in ("data", "image", "cog", "dgm1", "dgm1-tif"))
                if not best or score > best[0]:
                    best = (score, href)
        if best:
            res.append(((f.get("properties") or {}).get("datetime") or "", best[1]))
    return [u for _, u in sorted(res, reverse=True)]


def _in(hh, E, N):
    return hh["x0"] <= E < hh["x0"] + hh["w"] * hh["sx"] and hh["y0"] - hh["h"] * hh["sy"] < N <= hh["y0"]


def _dgm_url(key, lon, lat, E, N):
    stoer = False
    if time.time() >= DGM_STAT.get("pause_ni", 0):
        try:
            for u in _stac_urls(lon, lat):
                hh = _cog_header(u)
                if _in(hh, E, N):
                    DGM_SRC[u] = "LGLN"
                    return u
        except Exception as e:
            DGM_STAT["fehler"] = "Niedersachsen: " + kurz(e, 150); DGM_STAT["pause_ni"] = time.time() + 900; stoer = True
    else:
        stoer = True
    if 50.3 <= lat <= 52.55 and 5.85 <= lon <= 9.5:
        if time.time() >= DGM_STAT.get("pause_nrw", 0):
            u = _wcs_url(int(E // 1000), int(N // 1000))
            try:
                hh = _cog_header(u)
                if _in(hh, E, N):
                    DGM_SRC[u] = "NRW"
                    return u
            except Exception as e:
                DGM_STAT["fehler"] = "NRW: " + kurz(e, 150); DGM_STAT["pause_nrw"] = time.time() + 900; stoer = True
        else:
            stoer = True
    return None if stoer else ""


def _dgm_vorladen(pts):
    import concurrent.futures as _cf
    kacheln = {}
    for lon, lat in pts:
        E, N = utm32(lon, lat)
        kacheln.setdefault("%d_%d" % (int(E // 1000), int(N // 1000)), (lon, lat, E, N))
    offen = [k for k in kacheln if k not in DGM_ITEMS]

    def item(k):
        lon, lat, E, N = kacheln[k]
        try:
            u = _dgm_url(k, lon, lat, E, N)
            if u is not None:
                DGM_ITEMS[k] = u
        except Exception as e:
            DGM_STAT["fehler"] = kurz(e, 160)
    if offen:
        with _cf.ThreadPoolExecutor(6) as ex:
            list(ex.map(item, offen))
    bloecke = set()
    for lon, lat in pts:
        E, N = utm32(lon, lat)
        u = DGM_ITEMS.get("%d_%d" % (int(E // 1000), int(N // 1000)))
        h = DGM_HDR.get(u) if u else None
        if not h or DGM_WCS in u:
            continue
        fx = (E - h["x0"]) / h["sx"] - 0.5; fy = (h["y0"] - N) / h["sy"] - 0.5
        tpr = (h["w"] + h["tw"] - 1) // h["tw"]
        for yy in (int(_m.floor(fy)), int(_m.floor(fy)) + 1):
            for xx in (int(_m.floor(fx)), int(_m.floor(fx)) + 1):
                xx = min(max(xx, 0), h["w"] - 1); yy = min(max(yy, 0), h["h"] - 1)
                idx = (yy // h["th"]) * tpr + xx // h["tw"]
                if (u, h["w"], idx) not in DGM_BLK:
                    bloecke.add((u, idx))

    def roh(ui):
        u, idx = ui
        h = DGM_HDR[u]
        try:
            _range(u, h["off"][idx], h["cnt"][idx], merken=True)
        except Exception as e:
            DGM_STAT["fehler"] = kurz(e, 160)
    if bloecke:
        with _cf.ThreadPoolExecutor(8) as ex:
            list(ex.map(roh, sorted(bloecke)))


def dgm_hoehen(pts, quellen=None):
    """pts: [[lon, lat], ...] -> Hoehen (m, NHN) oder None (ausserhalb NI/NRW, NoData oder Stoerung)."""
    if len(pts) >= 60:
        try:
            _dgm_vorladen(pts)
        except Exception as e:
            log("   DGM-Vorladen: %s" % kurz(e, 160))
    out = []
    for lon, lat in pts:
        E, N = utm32(lon, lat)
        kk = "%d_%d" % (int(E // 1000), int(N // 1000))
        val = None
        with DGM_LOCK:
            url = DGM_ITEMS.get(kk)
            if url is None:
                url = _dgm_url(kk, lon, lat, E, N)
                if url is not None:
                    DGM_ITEMS[kk] = url
            if url:
                try:
                    val = _cog_value(url, _cog_header(url), E, N)
                    if val is not None and quellen is not None:
                        quellen.add(DGM_SRC.get(url, "LGLN"))
                except Exception as e:
                    DGM_STAT["fehler"] = kurz(e, 160)
        DGM_STAT["ok" if val is not None else "leer"] += 1
        out.append(None if val is None else round(val, 2))
    return out


# ------------------------------------------------------------------ Tourenplanung auf dem eigenen Netz
# Die Runde folgt einer gedachten Ellipse durch den Start (verschiedene Richtungen, rund oder gestreckt). Anstiege nahe
# dieser Ellipse werden als Stuetzpunkte gewaehlt, bis die Hoehenmeter reichen; Pflicht-Anstiege und Wegpunkte kommen
# immer hinein, Luecken werden mit Formpunkten gefuellt. Zwischen den Stuetzpunkten sucht A* den besten Weg. Wenden ist
# ausgeschlossen: kein Weg zurueck ueber die eben befahrene Kante, Anstiege nur in Fahrtrichtung, keine Sackgassen-Anstiege.
RANG_FAKTOR = {"normal": {0: 1.0, 1: 1.08, 2: 1.3, 3: 1.75}, "meiden": {0: 1.0, 1: 1.15, 2: 1.6, 3: 2.6},
               "stark": {0: 1.0, 1: 1.3, 2: 2.3, 3: 4.0}}
STANDARD = {"haupt": "meiden", "doppelt": "meiden", "sperrungen": True, "richtung": None, "form": "auto", "intens": "normal",
            "pflicht": [], "ohne": [], "via": [], "zonen": [], "wind": None, "tol_km": 8, "tol_hm": 100, "varianten": 3, "neu": False,
            "bergab_gross": False}


class Planer:
    def __init__(self, netz, modus, haupt="meiden"):
        self.n, self.modus, self.haupt = netz, modus, haupt
        grenze = MODI.get(modus, 1)
        K = netz.kanten
        fak = RANG_FAKTOR.get(haupt, RANG_FAKTOR["meiden"])
        self.erlaubt = [netz.wege[k[4]][1] <= grenze for k in K]
        self.adj = {}
        self.kosten = [0.0] * (2 * len(K))
        for e, (u, v, g, L, wid) in enumerate(K):
            if not self.erlaubt[e]:
                continue
            w = netz.wege[wid]
            f = fak.get(w[4], 1.0) * (1.0 if w[2] else 1.12) * (1.0 if w[1] == 0 else 1.06 if w[1] == 1 else 1.15)
            if w[3] in (0, 1):
                self.adj.setdefault(u, []).append((v, 2 * e))
                self.kosten[2 * e] = L * f
            if w[3] in (0, -1):
                self.adj.setdefault(v, []).append((u, 2 * e + 1))
                self.kosten[2 * e + 1] = L * f
        self.grad = {n: len({x for x, _ in a}) for n, a in self.adj.items()}
        self.verbot = {}
        for von, via, nach, nur in netz.verbote:
            i = netz.idx.get(via)
            if i is not None:
                self.verbot.setdefault(i, []).append((von, nach, nur))
        self.hm = None
        self.sperr, self.gefahren, self.zonen = set(), set(), set()
        self.anstiege = []

    def von(self, de):
        k = self.n.kanten[de >> 1]
        return k[0] if de & 1 == 0 else k[1]

    def nach(self, de):
        k = self.n.kanten[de >> 1]
        return k[1] if de & 1 == 0 else k[0]

    def hoehen_vorbereiten(self):
        """Hoehengewinn je Kante und Richtung (Gelaenderaster, alle 25 m, leicht geglaettet)."""
        if self.hm is not None:
            return
        auf = array.array("f", [0.0]) * (2 * len(self.n.kanten))
        for e, k in enumerate(self.n.kanten):
            if not self.erlaubt[e]:
                continue
            g, L = k[2], k[3]
            xs, ys = g[0::2], g[1::2]
            cum = [0.0]
            for i in range(1, len(xs)):
                cum.append(cum[-1] + hav(xs[i - 1], ys[i - 1], xs[i], ys[i]))
            ab = _abtasten(xs, ys, cum, 0, L, 25) if L > 25 else [(xs[0], ys[0], 0), (xs[-1], ys[-1], 0)]
            try:
                h = glatt([ter_hoehe(x, y) for x, y, _ in ab], 1)
            except Fehler:
                continue
            if self.n.wege[k[4]][6]:
                h = [h[0] + (h[-1] - h[0]) * i / max(1, len(h) - 1) for i in range(len(h))]
            auf[2 * e] = sum(max(0.0, b - a) for a, b in zip(h, h[1:]))
            auf[2 * e + 1] = sum(max(0.0, a - b) for a, b in zip(h, h[1:]))
        self.hm = auf
        self.kosten_h = [max(0.4 * k, k - 8.0 * auf[i]) if k else 0.0 for i, k in enumerate(self.kosten)]   # huegelig
        self.kosten_f = [k + 6.0 * auf[i] if k else 0.0 for i, k in enumerate(self.kosten)]                 # flach

    def naechster(self, lon, lat, min_grad=2):
        best, bd = None, 1e18
        c = math.cos(math.radians(lat))
        for n, gr in self.grad.items():
            if gr < min_grad:
                continue
            d = ((self.n.lon[n] - lon) * c) ** 2 + (self.n.lat[n] - lat) ** 2
            if d < bd:
                best, bd = n, d
        return best, (math.sqrt(bd) * 111320 if best is not None else 1e9)

    def _zellen(self):
        if not hasattr(self, "_zx"):
            z = {}
            for e, k in enumerate(self.n.kanten):
                if self.erlaubt[e]:
                    g = k[2]
                    for i in range(0, len(g), 2):
                        z.setdefault((int(g[i + 1] / 0.0005), int(g[i] / 0.0008)), set()).add(e)
            self._zx = z
        return self._zx

    def sperrungen_setzen(self, feats):
        """Kanten bis 20 m neben aktuellen Vollsperrungen: stark abgewertet, nicht verboten (Rad unklar)."""
        self.sperr = set()
        z = self._zellen()
        for f in feats or []:
            p = f.get("properties") or {}
            if p.get("art") != "sperrung" or p.get("geplant"):
                continue
            geo = f.get("geometry") or {}
            linien = geo.get("coordinates") or []
            if geo.get("type") == "LineString":
                linien = [linien]
            for lin in linien:
                for a, b in zip(lin, lin[1:]):
                    n = max(1, int(hav(a[0], a[1], b[0], b[1]) // 15))
                    for i in range(n + 1):
                        x, y = a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n
                        self.sperr.update(z.get((int(y / 0.0005), int(x / 0.0008)), ()))

    def zonen_setzen(self, zonen):
        """Eigene Sperrungen: Kanten mit einem Punkt im Kreis werden nicht befahren."""
        self.zonen = set()
        for lon, lat, r in zonen or []:
            c = math.cos(math.radians(lat))
            for e, k in enumerate(self.n.kanten):
                if self.erlaubt[e]:
                    g = k[2]
                    if any(math.hypot((g[i] - lon) * c * 111320, (g[i + 1] - lat) * 110570) <= r for i in range(0, len(g), 2)):
                        self.zonen.add(e)

    def gefahren_setzen(self, zellen):
        self.gefahren = set()
        if not zellen:
            return
        for e, k in enumerate(self.n.kanten):
            if self.erlaubt[e]:
                g = k[2]
                pts = [(g[i], g[i + 1]) for i in range(0, len(g), 2)]
                if sum(_zelle(x, y) in zellen for x, y in pts) >= 0.6 * len(pts):
                    self.gefahren.add(e)

    # ---------- Wegsuche
    def astar(self, s, t, verbot, benutzt, start_verbot=None, huegel=0):
        o = self.opt
        lon, lat, K = self.n.lon, self.n.lat, self.n.kanten
        kosten = self.kosten_h if huegel == 1 else self.kosten_f if huegel == -1 else self.kosten
        tx, ty = lon[t], lat[t]
        c = math.cos(math.radians(ty)) * 111320
        fh = 0.4 if huegel == 1 else 0.98
        h = lambda n: math.hypot((lon[n] - tx) * c, (lat[n] - ty) * 110570) * fh
        f_doppelt = 3.0 if o["doppelt"] == "meiden" else 1.3
        f_sperr = 6.0 if o["sperrungen"] else 1.0
        neu = o["neu"]
        # Schalter "bergab groessere, bergauf kleinere Strassen": bergauf auf Strassen ab Kreisstrassen-Rang teurer (langsam im
        # Verkehr), bergab dort guenstiger (breit, gute Sicht, meist glatter Belag); kleine Strassen bergauf leicht bevorzugt.
        bg = o.get("bergab_gross") and self.hm is not None
        hm_, Kl = self.hm, K
        g, pred = {s: 0.0}, {s: None}
        heap = [(h(s), 0.0, s)]
        while heap:
            _, gc, n = heapq.heappop(heap)
            if n == t:
                break
            if gc > g[n]:
                continue
            pe = pred[n]
            vb = self.verbot.get(n)
            for m, de in self.adj.get(n, ()):
                e = de >> 1
                if e in verbot or e in self.zonen or (pe is not None and (pe >> 1) == e) or (n == s and start_verbot is not None and e == start_verbot):
                    continue
                if vb and pe is not None:
                    wi, wo = K[pe >> 1][4], K[e][4]
                    if any(von == wi and ((nur and nach != wo) or (not nur and nach == wo)) for von, nach, nur in vb):
                        continue
                cc = kosten[de]
                if bg:
                    Lk, rg = Kl[e][3], self.n.wege[Kl[e][4]][4]
                    auf_, ab_ = hm_[de] / Lk, hm_[de ^ 1] / Lk
                    if auf_ > 0.03:
                        cc *= 1.18 if rg >= 1 else 0.94
                    elif ab_ > 0.03 and rg >= 1:
                        cc *= 0.88
                if e in benutzt:
                    cc *= f_doppelt
                if e in self.sperr:
                    cc *= f_sperr
                if neu and e in self.gefahren:
                    cc *= 1.25
                ng = gc + cc
                if ng < g.get(m, 1e18):
                    g[m] = ng
                    pred[m] = de
                    heapq.heappush(heap, (ng + h(m), ng, m))
        if t not in pred:
            return None
        weg, n = [], t
        while pred[n] is not None:
            de = pred[n]
            weg.append(de)
            n = self.von(de)
        return weg[::-1]

    # ---------- Anstiege auf das Netz legen
    def anstiege_zuordnen(self, liste):
        n = self.n
        schl = {}
        for e, (u, v, _, _, wid) in enumerate(n.kanten):
            schl[(n.osm[u], n.osm[v], wid)] = 2 * e
            schl[(n.osm[v], n.osm[u], wid)] = 2 * e + 1
        out = []
        grenze = MODI.get(self.modus, 1)
        for c in liste:
            if c["kl"] > grenze or not c.get("kanten"):
                continue
            des = [schl.get(tuple(k)) for k in c["kanten"]]
            if any(d is None or not self.erlaubt[d >> 1] for d in des):
                continue
            if any(self.kosten[d] == 0 for d in des):
                continue
            a, b = self.von(des[0]), self.nach(des[-1])
            if self.grad.get(a, 0) < 2 or self.grad.get(b, 0) < 2:
                continue
            out.append({"c": c, "des": des, "a": a, "b": b,
                        "mx": (c["linie"][0][0] + c["linie"][-1][0]) / 2, "my": (c["linie"][0][1] + c["linie"][-1][1]) / 2})
        self.anstiege = out
        return out

    # ---------- Eine Runde bauen
    def runde(self, start, ziel, stuetzen, huegel=0):
        weg, benutzt, pos, letzte = [], set(), start, None
        for art, x in stuetzen + [("ziel", ziel)]:
            pflicht = art in ("pflicht", "via", "ziel")
            if art in ("anstieg", "pflicht"):
                verbot = {d >> 1 for d in x["des"]}
                teil = self.astar(pos, x["a"], verbot, benutzt, letzte, huegel) if pos != x["a"] else []
                if teil is None or (teil and (teil[-1] >> 1) == (x["des"][0] >> 1)) or (not teil and letzte == (x["des"][0] >> 1)):
                    if pflicht:
                        return None
                    continue
                weg += teil + x["des"]
                benutzt.update(d >> 1 for d in teil + x["des"])
                pos, letzte = x["b"], x["des"][-1] >> 1
            else:
                if x == pos:
                    continue
                teil = self.astar(pos, x, set(), benutzt, letzte, huegel)
                if teil is None:
                    if pflicht:
                        return None
                    continue
                weg += teil
                benutzt.update(d >> 1 for d in teil)
                pos, letzte = x, (teil[-1] >> 1) if teil else letzte
        return weg

    def bewerten(self, weg, km, hm):
        o, K = self.opt, self.n.kanten
        L = sum(K[d >> 1][3] for d in weg)
        zahl = {}
        for d in weg:
            zahl[d >> 1] = zahl.get(d >> 1, 0) + 1
        doppelt = sum(K[e][3] * (z - 1) for e, z in zahl.items() if z > 1) / max(1, L)
        wende = sum(1 for a, b in zip(weg, weg[1:]) if (a >> 1) == (b >> 1))
        auf = sum(self.hm[d] for d in weg)
        tk = o["tol_km"] / 100.0
        dl = (L / 1000 - km) / km
        s = abs(dl) if abs(dl) <= tk else tk + (abs(dl) - tk) * 6
        if dl < 0:
            s *= 1.4                                         # lieber etwas laenger als zu kurz
        dh = abs(auf - hm)
        s += dh / o["tol_hm"] * 0.4 if dh <= o["tol_hm"] else 0.4 + (dh - o["tol_hm"]) / max(hm, 200) * 3
        s += doppelt * (4 if o["doppelt"] == "meiden" else 1) + wende * 5
        s += sum(K[e][3] for e in zahl if e in self.sperr) / max(1, L) * (20 if o["sperrungen"] else 0)
        if o["wind"] and o["wind"].get("v", 0) >= 8:            # Gegenwind lieber auf der ersten Haelfte
            s += self.wind_bilanz(weg, L) * min(1.0, o["wind"]["v"] / 25) * 0.6
        return {"score": s, "L": L, "hm": auf, "doppelt": doppelt, "wende": wende}

    def wind_bilanz(self, weg, L):
        """-1 = Gegenwind nur hinaus, +1 = Gegenwind nur heimwaerts."""
        von = math.radians(self.opt["wind"]["r"])
        K, lon, lat = self.n.kanten, self.n.lon, self.n.lat
        d, h1, h2 = 0.0, 0.0, 0.0
        for de in weg:
            k = K[de >> 1]
            a, b = (k[0], k[1]) if de & 1 == 0 else (k[1], k[0])
            kurs = math.atan2((lon[b] - lon[a]) * math.cos(math.radians(lat[a])), lat[b] - lat[a])
            g = math.cos(kurs - von) * k[3]
            if d < L / 2:
                h1 += g
            else:
                h2 += g
            d += k[3]
        return (h2 - h1) / max(1.0, L)

    # ---------- Planung
    def planen(self, lon, lat, km, hm, ende=None, opt=None, fortschritt=lambda f, t: None):
        self.opt = dict(STANDARD, **(opt or {}))
        o = self.opt
        self.hoehen_vorbereiten()
        s, abst = self.naechster(lon, lat)
        if s is None or abst > 1500:
            raise Fehler(400, "Startpunkt liegt nicht im aufgebauten Straßennetz")
        z = s
        if ende:
            z, abst2 = self.naechster(ende[0], ende[1])
            if abst2 > 1500:
                raise Fehler(400, "Zielpunkt liegt nicht im aufgebauten Straßennetz")
        sx, sy = self.n.lon[s], self.n.lat[s]
        mx, my = 111320 * math.cos(math.radians(sy)), 110570.0
        ohne = set(o["ohne"])
        frei = [x for x in self.anstiege if x["c"]["id"] not in ohne]
        self.pflicht = [x for x in frei if x["c"]["id"] in set(o["pflicht"])]
        fehlende = set(o["pflicht"]) - {x["c"]["id"] for x in self.pflicht}
        self.kandidaten_pool = [x for x in frei if x not in self.pflicht]
        self.via = []
        for vx, vy in o["via"]:
            n, d = self.naechster(vx, vy)
            if n is None or d > 1500:
                raise Fehler(400, "Ein Wegpunkt liegt nicht im aufgebauten Straßennetz")
            self.via.append(n)
        # Richtungen und Formen
        art = 1 if hm / km >= 5 else -1 if hm / km < 3 else 0
        if o["form"] == "rund":
            formen = (1.0,)
        elif o["form"] == "gestreckt":
            formen = (1.7,)
        else:
            formen = (1.0, 1.7)
        ziele = [(x["mx"], x["my"]) for x in self.pflicht] + [(self.n.lon[n], self.n.lat[n]) for n in self.via]
        if ende:
            achse = math.degrees(math.atan2((self.n.lon[z] - sx) * mx, (self.n.lat[z] - sy) * my))
            rich = [achse + d for d in (-50, -25, 0, 25, 50)]
        elif o["richtung"] is not None:
            rich = [float(o["richtung"]) + d for d in (-40, -20, 0, 20, 40)]
        elif ziele:
            cx_, cy_ = sum(p[0] for p in ziele) / len(ziele), sum(p[1] for p in ziele) / len(ziele)
            achse = math.degrees(math.atan2((cx_ - sx) * mx, (cy_ - sy) * my))
            rich = [achse + d for d in (-60, -30, 0, 30, 60)]
        else:
            rich = list(range(0, 360, 30))
        varianten = []
        for i, r in enumerate(rich):
            for rho in formen:
                if len(formen) == 2 and not ende and not ziele and o["richtung"] is None and rho > 1 and i % 2:
                    continue                                    # bei freier Richtung gestreckte Form nur jede zweite Richtung
                varianten.append((r, rho, art if (i % 2 == 1 or rho > 1) else 0))
        kand, anteil, lern = [], 0.55, []
        for vi, (r, rho, hg) in enumerate(varianten):
            fortschritt(0.1 + 0.6 * vi / len(varianten), "Variante %d von %d" % (vi + 1, len(varianten)))
            # Umwegfaktor des Netzes lernen: Soll/Ist der bisherigen Varianten (Median) skaliert die naechste Ellipse
            sk = sorted(lern)[len(lern) // 2] if lern else 1.0
            w = self._variante(s, z, sx, sy, mx, my, r, rho, km, hm, anteil, sk, hg)
            if w:
                kand.append(w)
                lern.append(max(0.5, min(2.0, w["skal"] * km * 1000 / max(1.0, w["ist"]["L"]))))
                q = [k["ist"]["hm"] / max(1.0, k["anstieg_hm"]) for k in kand if k["anstieg_hm"] > 30]
                if q:
                    anteil = max(0.2, min(0.9, 1 / (sum(q) / len(q))))
        if not kand:
            raise Fehler(404, "Keine passende Tour gefunden. Wegpunkte, Pflicht-Anstiege oder Sperrungen prüfen.")
        kand.sort(key=lambda k: k["ist"]["score"])
        fein = []
        for i, k in enumerate(kand[:6]):
            fortschritt(0.7 + 0.25 * i / 6, "Feinabstimmung %d von %d" % (i + 1, min(6, len(kand))))
            best = k
            for _ in range(3):                      # bis zu drei Korrekturschritte auf Laenge und Hoehenmeter
                ist = best["ist"]
                skal = max(0.6, min(1.6, km * 1000 / max(1.0, ist["L"])))
                if abs(ist["L"] / 1000 - km) / km * 100 <= o["tol_km"] * 0.5 and abs(ist["hm"] - hm) <= o["tol_hm"] * 0.8:
                    break
                hm_neu = max(0, hm + (hm - ist["hm"]) * 0.8)
                hg = 1 if ist["hm"] < hm - o["tol_hm"] else -1 if ist["hm"] > hm + o["tol_hm"] else best["huegel"]
                w = self._variante(s, z, sx, sy, mx, my, best["rich"], best["rho"], km, hm_neu, anteil, best["skal"] * skal, hg)
                if not w or w["ist"]["score"] >= best["ist"]["score"]:
                    break
                best = w
            fein.append(best)
        fein += kand[6:]
        fein.sort(key=lambda k: k["ist"]["score"])
        auswahl = []
        for k in fein:
            ks = {d >> 1 for d in k["weg"]}
            if all(len(ks & a["menge"]) / max(1, len(ks | a["menge"])) < 0.5 for a in auswahl):
                k["menge"] = ks
                auswahl.append(k)
            if len(auswahl) >= int(o["varianten"]):
                break
        info = {"varianten": len(kand), "anteil": round(anteil, 2), "anstiege_im_netz": len(self.anstiege)}
        if fehlende:
            info["hinweis"] = "%d Pflicht-Anstieg(e) im gewählten Belag nicht befahrbar und daher weggelassen." % len(fehlende)
        return [self.ergebnis(k) for k in auswahl], info

    def _variante(self, s, z, sx, sy, mx, my, rich, rho, km, hm, anteil, skal, huegel=0):
        o = self.opt
        U = km * 1000 / 1.25 * skal
        b = U / (math.pi * (3 * (rho + 1) - math.sqrt((3 * rho + 1) * (rho + 3))))
        a = rho * b
        th = math.radians(rich)
        ux, uy = math.sin(th), math.cos(th)
        cx, cy = ux * a, uy * a

        def lage(px, py):
            px, py = (px - sx) * mx - cx, (py - sy) * my - cy
            u, v = px * ux + py * uy, -px * uy + py * ux
            phi = math.atan2(v / b, u / a)
            return math.hypot(u / a, v / b), phi, (phi - math.pi) % (2 * math.pi)
        stuetz, summe, belegt = [], 0.0, []
        for x in self.pflicht:
            _, _, t = lage(x["mx"], x["my"])
            stuetz.append((t, ("pflicht", x)))
            summe += x["c"]["gain"]
            belegt.append(t)
        for n in self.via:
            _, _, t = lage(self.n.lon[n], self.n.lat[n])
            stuetz.append((t, ("via", n)))
            belegt.append(t)
        bedarf = hm * anteil - summe
        kandidaten = []
        steil = {"locker": -0.25, "normal": 0.0, "hart": 0.25}.get(o["intens"], 0.0)
        for x in self.kandidaten_pool:
            q, phi, t = lage(x["mx"], x["my"])
            if not 0.55 <= q <= 1.4 or t < 0.25 or t > 2 * math.pi - 0.25:
                continue
            c = x["c"]
            ax, ay = (c["linie"][-1][0] - c["linie"][0][0]) * mx, (c["linie"][-1][1] - c["linie"][0][1]) * my
            au, av = ax * ux + ay * uy, -ax * uy + ay * ux
            tu, tv = -a * math.sin(phi), b * math.cos(phi)
            ausr = (au * tu + av * tv) / (math.hypot(au, av) * math.hypot(tu, tv) + 1e-9)
            if ausr < -0.3:
                continue
            wert = abs(q - 1) * 2 - ausr * 0.3 - min(c["gain"], 120) / 120 - steil * (c["avg"] - 5) / 3
            if o["intens"] == "locker" and c["max100"] > 10:
                wert += 1.0
            kandidaten.append((wert, t, x))
        for wert, t, x in sorted(kandidaten, key=lambda k: k[0]):
            if bedarf <= 0:
                break
            if any(abs(t - t2) < 0.35 for t2 in belegt):
                continue
            stuetz.append((t, ("anstieg", x)))
            belegt.append(t)
            bedarf -= x["c"]["gain"]
            summe += x["c"]["gain"]
        if not z or z == s:
            for tf in (math.pi * 0.5, math.pi, math.pi * 1.5):
                if all(abs(tf - t) > 0.9 for t in belegt):
                    phi = tf + math.pi
                    px, py = a * math.cos(phi), b * math.sin(phi)
                    wx, wy = cx + px * ux - py * uy, cy + px * uy + py * ux
                    n, d = self.naechster(sx + wx / mx, sy + wy / my, 3)
                    if n is not None and d < 2500:
                        stuetz.append((tf, ("punkt", n)))
        stuetz.sort(key=lambda k: k[0])
        weg = self.runde(s, z, [x for _, x in stuetz], huegel)
        if not weg:
            return None
        return {"weg": weg, "ist": self.bewerten(weg, km, hm), "rich": rich, "rho": rho, "skal": skal, "anstieg_hm": summe, "huegel": huegel}

    # ---------- Ergebnis aufbereiten
    def ergebnis(self, k):
        K, W = self.n.kanten, self.n.wege
        xs, ys, kante = [], [], []
        for d in k["weg"]:
            g = K[d >> 1][2]
            n = len(g) // 2
            reihe = range(n) if d & 1 == 0 else range(n - 1, -1, -1)
            for j, i in enumerate(reihe):
                if j == 0 and xs:
                    continue
                xs.append(g[2 * i]); ys.append(g[2 * i + 1])
                if j:
                    kante.append(d)
        cum = [0.0]
        for i in range(1, len(xs)):
            cum.append(cum[-1] + hav(xs[i - 1], ys[i - 1], xs[i], ys[i]))
        L = cum[-1]
        ab = _abtasten(xs, ys, cum, 0, L, 20)
        e = bereinige([ter_hoehe(x, y) for x, y, _ in ab], 20, [W[K[kante[i] >> 1][4]][6] for _, _, i in ab])
        pos = {}
        for i, d in enumerate(k["weg"]):
            pos.setdefault(d, []).append(i)
        kstart = [0.0]
        for d in k["weg"]:
            kstart.append(kstart[-1] + K[d >> 1][3])
        auf_route, gesehen = [], set()
        for x in self.anstiege:
            for i in pos.get(x["des"][0], ()):
                if k["weg"][i:i + len(x["des"])] == x["des"] and x["c"]["id"] not in gesehen:
                    gesehen.add(x["c"]["id"])
                    c = x["c"]
                    g = K[x["des"][0] >> 1][2]
                    ex, ey = (g[0], g[1]) if x["des"][0] & 1 == 0 else (g[-2], g[-1])
                    vor = hav(ex, ey, *c["linie"][0])
                    auf_route.append({"id": c["id"], "name": c["name"], "von": round(kstart[i] + vor), "bis": round(kstart[i] + vor + c["len"]),
                                      "len": c["len"], "gain": c["gain"], "avg": c["avg"], "max100": c["max100"], "cat": c["cat"], "kurz": c["kurz"]})
        auf_route.sort(key=lambda r: r["von"])
        for r in auf_route:                                     # Profil in den Anstiegen aus DGM1, Uebergaenge angeglichen
            c = next(x["c"] for x in self.anstiege if x["c"]["id"] == r["id"])
            i0, i1 = int(r["von"] // 20), min(len(e) - 1, int(r["bis"] // 20))
            if i1 - i0 < 2:
                continue
            off = e[i0] - c["e"][0]
            sprung = e[i1] - (c["e"][-1] + off)
            for i in range(i0, i1 + 1):
                j = min(len(c["e"]) - 1, int(round((i - i0) * 20 / c["schritt"])))
                e[i] = c["e"][j] + off
            for i in range(i1 + 1, min(len(e), i1 + 16)):
                e[i] -= sprung * (1 - (i - i1) / 16)
        hm_auf = sum(max(0.0, b - a) for a, b in zip(e, e[1:]))
        teile, strassen = {}, {}
        for d in k["weg"]:
            w = W[K[d >> 1][4]]
            teile[w[1]] = teile.get(w[1], 0) + K[d >> 1][3]
            r = "Hauptstraße" if w[4] == 3 else "Landstraße" if w[4] == 2 else "Kreisstraße" if w[4] == 1 else "Nebenstraße/Radweg"
            strassen[r] = strassen.get(r, 0) + K[d >> 1][3]
        poi, zellen = [], {}
        for i in range(0, len(xs), 3):
            zellen.setdefault((int(ys[i] / 0.002), int(xs[i] / 0.003)), []).append(i)
        for p in self.n.poi:
            nah = zellen.get((int(p[3] / 0.002), int(p[2] / 0.003)), [])
            best = min(((hav(p[2], p[3], xs[i], ys[i]), i) for i in nah), default=None)
            if best and best[0] < 150:
                poi.append({"art": p[0], "name": p[1], "lon": p[2], "lat": p[3], "km": round(cum[best[1]] / 1000, 1), "zeiten": p[4]})
        poi.sort(key=lambda p: p["km"])
        tempo = self.opt.get("tempo") or FAHRTEN.get("tempo") or 26.0
        return {"km": round(L / 1000, 1), "hm": round(hm_auf), "doppelt": round(k["ist"]["doppelt"] * 100, 1), "wende": k["ist"]["wende"],
                "linie": [[round(x, 6), round(y, 6)] for x, y in zip(xs, ys)], "profil": [round(v, 1) for v in e], "schritt": 20,
                "anstiege": auf_route, "belag": {str(a): round(b / L, 3) for a, b in teile.items()},
                "strassen": {a: round(b / L, 3) for a, b in strassen.items()}, "poi": poi[:80],
                "sperrung_m": round(sum(K[d >> 1][3] for d in k["weg"] if (d >> 1) in self.sperr)),
                "gefahren": round(sum(K[d >> 1][3] for d in k["weg"] if (d >> 1) in self.gefahren) / L, 3),
                "wind": round(self.wind_bilanz(k["weg"], L), 2) if self.opt.get("wind") else None,
                "zeit_h": round(L / 1000 / tempo + (hm_auf / 1000 * 0.25 if self.opt.get("tempo") else 0), 2), "tempo": tempo,
                "richtung": round(k["rich"]) % 360, "form": "gestreckt" if k["rho"] > 1.2 else "rund",
                "quelle": "Profil aus Geländeraster 30 m, Anstiege aus DGM1"}


# ------------------------------------------------------------------ Fahrt-Details: Profil, Leistungsdaten, gefahrene Anstiege
FAHRT_V = 2


def _mittel(werte):
    w = [v for v in werte if isinstance(v, (int, float))]
    return sum(w) / len(w) if w else None


def _np(zeit, watt):
    """Normalized Power: 30-s-gleitender Mittelwert auf 1-s-Raster, 4. Potenz, Mittel, 4. Wurzel. Luecken > 10 s zaehlen als Pause."""
    sek = []
    for (t0, p0), (t1, _) in zip(zip(zeit, watt), zip(zeit[1:], watt[1:])):
        if t0 is None or t1 is None or p0 is None:
            continue
        d = int(t1 - t0)
        if 0 < d <= 10:
            sek += [p0] * d
    if len(sek) < 300:
        return None
    s, out = sum(sek[:30]), []
    for i in range(30, len(sek)):
        out.append((s / 30) ** 4)
        s += sek[i] - sek[i - 30]
    return round((sum(out) / len(out)) ** 0.25)


def _sekunden(zeit, werte):
    """Messwerte auf ein 1-s-Raster (nur Fahrt: Luecken ueber 10 s gelten als Pause und werden ausgelassen)."""
    sek = []
    for (t0, w0), t1 in zip(zip(zeit, werte), zeit[1:]):
        if t0 is None or t1 is None or w0 is None:
            continue
        d = int(t1 - t0)
        if 0 < d <= 10:
            sek += [w0] * d
    return sek


def _spitzen(sek, dauern=(5, 60, 300, 1200, 3600)):
    """Hoechster Mittelwert ueber die jeweilige Dauer (gleitendes Fenster)."""
    out = {}
    for n in dauern:
        if len(sek) < n:
            continue
        s = sum(sek[:n]); best = s
        for i in range(n, len(sek)):
            s += sek[i] - sek[i - n]
            if s > best:
                best = s
        out[str(n)] = round(best / n)
    return out


def _verteilung(sek, grenzen):
    """Anteil der Zeit je Bereich; grenzen [a, b, c] -> < a, a-b, b-c, >= c."""
    if not sek:
        return None
    z = [0] * (len(grenzen) + 1)
    for v in sek:
        z[bisect.bisect_right(grenzen, v)] += 1
    return [round(x / len(sek), 3) for x in z]


def fahrt_details(tid):
    pfad = os.path.join(DATA, "fahrten", "f%d.json.gz" % tid)
    try:
        with gzip.open(pfad, "rt", encoding="utf-8") as f:
            d = json.load(f)
        if d.get("v") == FAHRT_V:
            return d
    except (OSError, ValueError, EOFError):
        pass
    if not rw_ok():
        raise Fehler(400, "Ride with GPS ist nicht eingerichtet")
    f = rw_fahrt(tid)
    m, P = f["trip"], f["pts"]
    if len(P) < 2:
        raise Fehler(404, "Fahrt enthält keine Trackpunkte")
    cum = [0.0]
    for a, b in zip(P, P[1:]):
        cum.append(cum[-1] + hav(a[0], a[1], b[0], b[1]))
    L = cum[-1]
    # Hoehe je 20 m (Geraetehoehe, sonst Gelaenderaster), Messreihen je 100 m
    hat_e = sum(1 for p in P if p[2] is not None) > 0.8 * len(P)
    prof, k = [], 0
    for i in range(int(L // 20) + 1):
        d = i * 20.0
        while k < len(P) - 2 and cum[k + 1] < d:
            k += 1
        if hat_e:
            a, b = P[k][2], P[k + 1][2]
            f_ = (d - cum[k]) / (cum[k + 1] - cum[k]) if cum[k + 1] > cum[k] else 0
            prof.append((a if a is not None else b or 0) + ((b - a) * f_ if a is not None and b is not None else 0))
        else:
            try:
                prof.append(ter_hoehe(P[k][0], P[k][1]))
            except Fehler:
                prof.append(prof[-1] if prof else 0)
    prof = bereinige(prof, 20)
    serien, k = {"watt": [], "puls": [], "kadenz": [], "tempo": []}, 0
    spalte = {"puls": 4, "watt": 5, "kadenz": 6}
    for i in range(int(L // 100) + 1):
        j = k
        while j < len(P) and cum[j] < (i + 1) * 100:
            j += 1
        teil = P[k:max(j, k + 1)]
        for n, c in spalte.items():
            v = _mittel([p[c] for p in teil])
            serien[n].append(round(v) if v is not None else None)
        t0, t1 = teil[0][3], P[min(j, len(P) - 1)][3]
        dist = cum[min(j, len(P) - 1)] - cum[k]
        serien["tempo"].append(round(dist / (t1 - t0) * 3.6, 1) if t0 and t1 and 0 < t1 - t0 < 600 and dist > 0 else None)
        k = j
    serien = {n: v for n, v in serien.items() if sum(1 for x in v if x is not None) > len(v) * 0.3}
    linie, letzte = [], None
    for p in P:
        if letzte is None or hav(letzte[0], letzte[1], p[0], p[1]) >= 15:
            linie.append([round(p[0], 6), round(p[1], 6)])
            letzte = p
    if linie[-1] != [round(P[-1][0], 6), round(P[-1][1], 6)]:
        linie.append([round(P[-1][0], 6), round(P[-1][1], 6)])
    zeit = [p[3] for p in P]
    watt = [p[5] for p in P]
    werte = lambda c: [p[c] for p in P if isinstance(p[c], (int, float))]
    mx = lambda c: max(werte(c)) if werte(c) else None
    d = {"v": FAHRT_V, "id": tid, "name": m.get("name") or "Fahrt", "datum": (m.get("departed_at") or "")[:16].replace("T", " "), "start": m.get("departed_at"),
         "km": round(L / 1000, 1), "hm": round(sum(max(0.0, b - a) for a, b in zip(prof, prof[1:]))),
         "hm_rwgps": round(m["elevation_gain"]) if m.get("elevation_gain") else None,
         "fahrzeit_s": m.get("moving_time"), "gesamtzeit_s": m.get("duration"),
         "tempo": round(L / 1000 / (m["moving_time"] / 3600), 1) if m.get("moving_time") else None,
         "tempo_max": round(max(werte(7)), 1) if werte(7) else (round(m["max_speed"], 1) if m.get("max_speed") else None),
         "watt": round(m["avg_watts"]) if m.get("avg_watts") else (round(_mittel(watt)) if _mittel(watt) else None),
         "watt_max": m.get("max_watts") or mx(5), "np": _np(zeit, watt),
         "puls": round(m["avg_hr"]) if m.get("avg_hr") else (round(_mittel(werte(4))) if werte(4) else None), "puls_max": m.get("max_hr") or mx(4),
         "kadenz": round(m["avg_cad"]) if m.get("avg_cad") else (round(_mittel(werte(6))) if werte(6) else None),
         "kcal": round(m["calories"]) if m.get("calories") else None,
         "temp": round(_mittel(werte(8)), 1) if werte(8) else None,
         "geraet": m.get("geraet") or {}, "hoehenquelle": "Gerät" if hat_e else "Geländeraster 30 m",
         "hm_runter": round(m["elevation_loss"]) if m.get("elevation_loss") else None,
         "watt_spitzen": _spitzen(_sekunden(zeit, watt)), "puls_spitzen": _spitzen(_sekunden(zeit, [p[4] for p in P]), (60, 300, 1200)),
         "kad_vert": _verteilung([v for v in _sekunden(zeit, [p[6] for p in P]) if v and v > 0], [70, 80, 90, 100]),
         "watt_vert": _verteilung(_sekunden(zeit, watt), [100, 150, 200, 250, 300, 400]),
         "rollen_anteil": (lambda w: round(sum(1 for v in w if v == 0) / len(w), 3) if w else None)(_sekunden(zeit, watt)),
         "linie": linie, "profil": [round(v, 1) for v in prof], "schritt": 20, "serien": serien, "serien_schritt": 100,
         "_pt": [[round(p[0], 6), round(p[1], 6), round(c), p[3], p[5], p[4]] for p, c in zip(P, cum)]}
    os.makedirs(os.path.dirname(pfad), exist_ok=True)
    schreibe(pfad, gzip.compress(json.dumps(d, separators=(",", ":")).encode(), 6))
    return d


LEISTUNG = {"schluessel": None, "daten": None}


def leistung():
    """Alle gefahrenen Anstiege aus den gespeicherten Fahrten: Befahrungen je Anstiegs-ID und ein einfaches Modell
    VAM = a + b * Steigung (kleinste Quadrate) fuer die Zeitprognose. Neu berechnet, wenn sich Fahrten oder Anstiege aendern."""
    ordner = os.path.join(DATA, "fahrten")
    dateien = sorted(f for f in (os.listdir(ordner) if os.path.isdir(ordner) else []) if f.endswith(".json.gz"))
    db = anstiege_db()
    sch = (tuple((f, os.path.getmtime(os.path.join(ordner, f))) for f in dateien), db.get("stand"), len(db.get("anstiege", [])))
    if LEISTUNG["schluessel"] == sch:
        return LEISTUNG["daten"]
    je_id, punkte = {}, []
    for f in dateien:
        try:
            with gzip.open(os.path.join(ordner, f), "rt", encoding="utf-8") as fh:
                d = json.load(fh)
            if "_pt" not in d:
                continue
            for a in fahrt_anstiege(d):
                if not a.get("dauer_s") or not a.get("vam") or a["dauer_s"] < 60:
                    continue
                if a["kmh"] and not (3 <= a["kmh"] <= 45):          # Pausen oder Fehlzuordnung
                    continue
                punkte.append((a["avg"], a["vam"]))
                if a.get("id"):
                    je_id.setdefault(a["id"], []).append({"dauer_s": a["dauer_s"], "datum": (d.get("start") or "")[:10], "fahrt": d.get("id"),
                                                          "watt": a.get("watt"), "puls": a.get("puls"), "vam": a["vam"]})
        except (OSError, ValueError, KeyError, EOFError):
            continue
    modell = None
    if len(punkte) >= 4:
        n = len(punkte)
        mx, my = sum(p[0] for p in punkte) / n, sum(p[1] for p in punkte) / n
        sxx = sum((p[0] - mx) ** 2 for p in punkte)
        b = sum((p[0] - mx) * (p[1] - my) for p in punkte) / sxx if sxx > 1e-6 else 0.0
        a = my - b * mx
        rest = sorted(p[1] / max(100.0, a + b * p[0]) for p in punkte)
        modell = {"a": round(a, 1), "b": round(b, 1), "n": n, "q25": round(rest[n // 4], 3), "q75": round(rest[(3 * n) // 4], 3)}
    for v in je_id.values():
        v.sort(key=lambda x: x["dauer_s"])
    LEISTUNG.update(schluessel=sch, daten={"je_id": je_id, "modell": modell})
    return LEISTUNG["daten"]


def prognose(c, m):
    """Erwartete Zeit (s) fuer einen Anstieg aus dem eigenen VAM-Modell, mit Spanne aus dem mittleren Streubereich."""
    if not m or not c.get("gain"):
        return None
    vam = max(150.0, m["a"] + m["b"] * c["avg"])
    t = c["gain"] / vam * 3600
    return {"s": round(t), "von": round(t / max(0.3, m["q75"])), "bis": round(t / max(0.3, m["q25"])), "n": m["n"]}


def fahrt_anstiege(d):
    """Anstiege der Datenbank, die auf der Fahrt in Fahrtrichtung liegen, mit Zeit, Leistung und VAM; sonst aus dem Profil."""
    pt = d["_pt"]
    zellen = {}
    for i, p in enumerate(pt):
        zellen.setdefault(_zelle(p[0], p[1]), []).append(i)

    def nahe(x, y, r=35):
        zy, zx = _zelle(x, y)
        out = []
        for a in (-1, 0, 1):
            for b in (-1, 0, 1):
                for i in zellen.get((zy + a, zx + b), ()):
                    if hav(x, y, pt[i][0], pt[i][1]) <= r:
                        out.append(i)
        return out
    gefunden = []
    for c in anstiege_db()["anstiege"]:
        lin = c["linie"]
        if not nahe(*lin[0]) or not nahe(*lin[-1]):
            continue
        mitte = lin[len(lin) // 2]
        if not nahe(*mitte):
            continue
        starts = sorted(nahe(*lin[0]))
        enden = sorted(nahe(*lin[-1]))
        gesehen = -1
        for s in starts:
            if s <= gesehen:
                continue
            e = next((e for e in enden if e > s and 0.7 * c["len"] <= pt[e][2] - pt[s][2] <= 1.4 * c["len"]), None)
            if e is None:
                continue
            gesehen = e
            gefunden.append((s, e, c))
    gefunden.sort(key=lambda x: x[0])
    belegt, liste = [], []
    for s, e, c in gefunden:                                   # sich ueberlappende Treffer: den laengeren behalten
        if any(s < b and e > a for a, b in belegt):
            continue
        belegt.append((s, e))
        liste.append((s, e, c["id"], c["name"], c["len"], c["gain"], c["avg"], c["max100"], c["cat"], "DGM1"))
    dists = [p[2] for p in pt]
    for x in erkenne(d["profil"], 20, CFG_AN):                 # ausserhalb des Gebiets oder nicht in der Datenbank: Fahrtprofil
        s = min(len(pt) - 1, bisect.bisect_left(dists, x["i0"] * 20))
        e = min(len(pt) - 1, bisect.bisect_left(dists, x["i1"] * 20))
        if e <= s or any(s < b and e > a for a, b in belegt):
            continue
        gipfel = min(((hav(pt[e][0], pt[e][1], g[1], g[2]), g[0]) for g in (MEM["netz"].gipfel if MEM.get("netz") else [])), default=(1e9, ""))
        name = ("Anstieg zum " + gipfel[1]) if gipfel[0] < 1500 else "Anstieg bei km %s" % ("%.1f" % (pt[s][2] / 1000)).replace(".", ",")
        liste.append((s, e, None, name, round(x["len"]), round(x["gain"], 1), round(x["avg"], 1), round(x["max100"], 1),
                      kategorie(x), "Fahrtprofil"))
    liste.sort(key=lambda x: x[0])
    out = []
    for s, e, cid, name, ln, gain, avg, m100, cat, quelle in liste:
        t0, t1 = pt[s][3], pt[e][3]
        dauer = t1 - t0 if t0 and t1 and t1 > t0 else None
        w = _mittel([p[4] for p in pt[s:e + 1]])
        h = _mittel([p[5] for p in pt[s:e + 1]])
        out.append({"id": cid, "name": name, "von": pt[s][2], "bis": pt[e][2], "len": ln, "gain": gain, "avg": avg, "max100": m100, "cat": cat,
                    "quelle": quelle, "dauer_s": dauer, "watt": round(w) if w else None, "puls": round(h) if h else None,
                    "vam": round(gain / (dauer / 3600)) if dauer else None, "kmh": round(ln / dauer * 3.6, 1) if dauer else None})
    return out


# ------------------------------------------------------------------ Netz, Anstiege und Planung im Hintergrund
# Zwei getrennte Auftraege: Netzaufbau (lang, einmalig je Gebiet) und Planung (Sekunden). Der Aufbau arbeitet in Stufen
# von innen nach aussen; nach jeder Stufe sind Netz und Anstiege fuer diesen Radius nutzbar. Planungen laufen parallel
# und warten nur, falls ihre Tour mehr Gebiet braucht als schon fertig ist.
def _leer(art):
    return {"laeuft": False, "art": art, "anteil": 0.0, "text": "", "fehler": "", "gebiet": None, "t0": 0, "ergebnis": None, "stufe": None}


NJOB, PJOB = _leer("netz"), _leer("plan")
AN_PFAD = os.path.join(NETZ, "anstiege.json")
AN = {"daten": None}
MEM = {"kac": None, "netz": None, "planer": {}}
MEMLOCK = threading.Lock()
STUFEN = (8, 15, 25, 35, 50, 70)          # erste Stufe klein: Anstiege und Planung in der Naehe sehr frueh nutzbar


def anstiege_db():
    if AN["daten"] is None:
        d = lies_json(AN_PFAD, {})
        AN["daten"] = d if d.get("v") == AN_V else {"v": AN_V, "anstiege": [], "gebiet": None}
    return AN["daten"]


def netz_laden(kac):
    with MEMLOCK:
        if MEM["kac"] != tuple(kac):
            MEM.update(kac=None, netz=None, planer={})
            MEM["netz"] = Netz([d for d in (kachel_lesen(i, k) for i, k in kac) if d])
            MEM["kac"] = tuple(kac)
        return MEM["netz"]


def _abdeckung(g, lat, lon):
    """Radius (km) um lat/lon, der im Gebiet g sicher enthalten ist."""
    return g["radius"] - hav(lon, lat, g["lon"], g["lat"]) / 1000 if g else -1.0


def diagnose(lat, lon):
    """Prueft, welche Strassenzuege an einem Punkt liegen und warum dort (k)ein Anstieg erkannt wird."""
    db = anstiege_db()
    g = db.get("gebiet")
    if not g:
        raise Fehler(409, "Noch kein Gebiet vorbereitet")
    with MEMLOCK:
        netz = MEM["netz"]
    if netz is None:
        netz = Netz([d for d in (kachel_lesen(i, k) for i, k in kacheln_um(g["lat"], g["lon"], g["radius"])) if d])
    nah = set()
    for e, (u, v, geo, L, wid) in enumerate(netz.kanten):
        if any(hav(lon, lat, geo[k], geo[k + 1]) < 60 for k in range(0, len(geo), 2)):
            nah.add(e)
    z = ["Punkt %.5f, %.5f · Gebiet %d km um %.4f, %.4f · %s" % (lat, lon, g["radius"], g["lat"], g["lon"],
         "liegt im Gebiet" if hav(lon, lat, g["lon"], g["lat"]) / 1000 < g["radius"] else "liegt AUSSERHALB des Gebiets")]
    if not nah:
        z.append("Kein Weg des Planers im Umkreis von 60 m. Die Straße fehlt im geladenen Netz (Wegtyp nicht abgefragt oder Kachel nicht geladen).")
        return {"text": "\n".join(z)}
    ketten = netz.ketten()
    nur = {ki for ki, k in enumerate(ketten) if any(e in nah for e, _ in k)}
    for ki in sorted(nur):
        xs, ys, cum, seg = netz.polylinie(ketten[ki])
        wege = []
        for e, _ in ketten[ki]:
            w = netz.wege[netz.kanten[e][4]]
            t = "%s · Klasse %d (%s)%s%s" % (w[5] or "ohne Namen", w[1], w[7], " · Einbahn" if w[3] else "", " · Brücke/Tunnel" if w[6] else "")
            if not wege or wege[-1][0] != t:
                wege.append([t, 0.0])
            wege[-1][1] += netz.kanten[e][3]
        z.append("")
        z.append("Straßenzug %d: %.0f m, %d Abschnitte" % (ki, cum[-1], len(ketten[ki])))
        z += ["  %5.0f m  %s" % (l, t) for t, l in wege]
    prot = []
    liste = anstiege_berechnen(netz, cfg=db.get("cfg") or CFG_AN, nur=nur, prot=prot)
    z += [""] + (prot or ["Keine Vorauswahl: Das Gelände steigt auf diesen Straßenzügen nicht genug (Raster)."])
    z += ["", "Ergebnis: %d Anstieg(e) nach Verbindung" % len(liste)]
    z += ["  %s: %.0f m, %.1f %%, %.0f hm, Klasse %d" % (c["name"] or "ohne Namen", c["len"], c["avg"], c["gain"], c["kl"]) for c in liste]
    imdb = [c for c in db["anstiege"] if any(hav(lon, lat, x, y) < 60 for x, y in c["linie"])]
    z += ["", "In der Datenbank an diesem Punkt: %d" % len(imdb)] + ["  %s: %d m, %.1f %%" % (c["name"], c["len"], c["avg"]) for c in imdb]
    z += ["", "DGM: %s" % json.dumps({k: v for k, v in DGM_STAT.items() if not k.startswith("pause")}, ensure_ascii=False)]
    return {"text": "\n".join(z)}


def anstiege_nachbessern():
    """Einmalig fuer Gebiete aus C5: getrennte Anstiegsteile verbinden, ohne das Gebiet neu aufzubauen (nur lokale Daten
    und wenige DGM1-Abfragen fuer die Luecken)."""
    db = anstiege_db()
    g = db.get("gebiet")
    if db.get("lz") or not g or not db.get("anstiege") or NJOB["laeuft"]:
        return
    try:
        netz = Netz([d for d in (kachel_lesen(i, k) for i, k in kacheln_um(g["lat"], g["lon"], g["radius"])) if d])
        vorher = len(db["anstiege"])
        liste = _luecken_schliessen([dict(c) for c in db["anstiege"]], netz, db.get("cfg") or CFG_AN)
        if NJOB["laeuft"]:
            return
        daten = dict(db, anstiege=liste, lz=1)
        schreibe(AN_PFAD, jdump(daten))
        with MEMLOCK:
            AN["daten"] = daten
        log("   Anstiege nachgebessert: %d -> %d" % (vorher, len(liste)))
    except Exception as e:
        log("!  Nachbessern: %s" % kurz(e, 200))


def _aufbauen(lat, lon, radius):
    if GEHOSTET.aufbauen(lat, lon, radius, lambda f, t: NJOB.update(anteil=round(min(0.999, f), 3), text=t, stufe=None)):
        return
    alt = anstiege_db().get("gebiet")
    stufen = [s for s in STUFEN if s < radius] + [radius]
    stufen = [s for s in stufen if _abdeckung(alt, lat, lon) < s - 0.5] or [radius]
    gesamt = len(kacheln_um(lat, lon, radius))
    for si, r in enumerate(stufen):
        kac = kacheln_um(lat, lon, r)

        def stand(fertig, phase, t, r=r, si=si):
            NJOB.update(anteil=round(min(0.999, 0.9 * fertig / gesamt + 0.1 * (si + phase) / len(stufen)), 3), text=t,
                        stufe={"km": r, "nr": si + 1, "von": len(stufen)})
        pre = "Stufe %d/%d (%d km): " % (si + 1, len(stufen), r)
        kacheln_laden(kac, lat, lon, lambda f, t: stand(f * len(kac), 0, pre + t))
        dl, dk = r / 111.2, r / (111.2 * math.cos(math.radians(lat)))
        stand(len(kac), 0.1, pre + "Geländehöhen …")
        ter_vorladen(lat - dl, lon - dk, lat + dl, lon + dk)
        netz = Netz([d for d in (kachel_lesen(i, k) for i, k in kac) if d])
        liste = anstiege_berechnen(netz, lambda f, t: stand(len(kac), 0.2 + 0.8 * f, pre + t))
        daten = {"v": AN_V, "gebiet": {"lat": lat, "lon": lon, "radius": r, "ziel": radius}, "stand": time.strftime("%Y-%m-%d %H:%M"),
                 "cfg": CFG_AN, "anstiege": liste, "lz": 1}
        schreibe(AN_PFAD, jdump(daten))
        with MEMLOCK:
            AN["daten"] = daten
            MEM.update(kac=tuple(kac), netz=netz, planer={})
        log("   Stufe %d km fertig: %d Kanten, %d Anstiege, Overpass %s" % (r, len(netz.kanten), len(liste), OV_STAT))


def _job(J, fn):
    J.update(laeuft=True, anteil=0.0, text="startet …", fehler="", t0=time.time(), ergebnis=None, stufe=None)

    def lauf():
        try:
            fn()
        except Fehler as e:
            log("!  %s: %s" % (J["art"], e))
            J.update(fehler=kurz(e, 300))
        except Exception as e:
            import traceback
            log("!  %s: %s" % (J["art"], traceback.format_exc()))
            J.update(fehler=kurz(e, 300))
        finally:
            J["laeuft"] = False
    threading.Thread(target=lauf, daemon=True).start()


def netz_job(lat, lon, radius):
    def fn():
        _aufbauen(lat, lon, radius)
        NJOB.update(anteil=1.0, text="Gebiet fertig: %d km, %d Anstiege, %.0f s" % (radius, len(anstiege_db()["anstiege"]), time.time() - NJOB["t0"]))
    NJOB["gebiet"] = {"lat": lat, "lon": lon, "radius": radius}
    _job(NJOB, fn)


def _zahl(x, lo, hi, std):
    try:
        return max(lo, min(hi, float(x)))
    except (TypeError, ValueError):
        return std


def plan_job(p):
    lat, lon = float(p["lat"]), float(p["lon"])
    km, hm = _zahl(p.get("km"), 10, 300, 80), _zahl(p.get("hm"), 0, 5000, 0)
    modus = p.get("modus") if p.get("modus") in MODI else "strasse"
    ende = [float(p["ende"]["lon"]), float(p["ende"]["lat"])] if p.get("ende") else None
    o = {k: p[k] for k in STANDARD if k in p}
    o["haupt"] = o.get("haupt") if o.get("haupt") in RANG_FAKTOR else "meiden"
    o["tol_km"], o["tol_hm"] = _zahl(o.get("tol_km"), 2, 30, 8), _zahl(o.get("tol_hm"), 20, 500, 100)
    o["varianten"] = int(_zahl(o.get("varianten"), 1, 6, 3))
    o["via"] = [[float(a), float(b)] for a, b in (o.get("via") or [])][:8]
    o["zonen"] = [[float(a), float(b), _zahl(r, 20, 3000, 100)] for a, b, r in (o.get("zonen") or [])][:50]
    if p.get("tempo"):
        o["tempo"] = _zahl(p["tempo"], 10, 50, 26)
    weit = max([hav(lon, lat, a, b) / 1000 for a, b in o["via"]] + [0])
    # Runde durch den Start: weitester Punkt hoechstens km/pi entfernt, Strassen sind kurviger -> km/3,4 + 3 km Reserve
    bedarf = max(km / 3.4 + 3, weit + 6) if not ende else hav(lon, lat, ende[0], ende[1]) / 2000 + km / 3.4 + 3
    stand = lambda f, t: PJOB.update(anteil=round(f, 3), text=t)

    def fn():
        t0 = time.time()
        # 1) Gebiet sicherstellen: fertig, wird gerade geladen (warten) oder neu anstossen
        while _abdeckung(anstiege_db().get("gebiet"), lat, lon) < bedarf - 0.5:
            ng = NJOB["gebiet"]
            if NJOB["laeuft"] and ng and _abdeckung(ng, lat, lon) >= bedarf - 0.5:
                g = anstiege_db().get("gebiet")
                stand(0.05, "Wartet auf das Gebiet: %d von %d km fertig (%s)" % (max(0, _abdeckung(g, lat, lon)), math.ceil(bedarf), NJOB["text"]))
                time.sleep(1.5)
                continue
            if NJOB["laeuft"]:
                raise Fehler(409, "Es wird gerade ein anderes Gebiet geladen. Nach dessen Abschluss erneut planen.")
            if NJOB["fehler"] and NJOB["gebiet"] and _abdeckung(NJOB["gebiet"], lat, lon) >= bedarf - 0.5 and time.time() - NJOB["t0"] < 5:
                raise Fehler(502, NJOB["fehler"])
            r = max(15.0, min(70.0, math.ceil(bedarf / 5) * 5))
            netz_job(lat, lon, r)
            time.sleep(0.5)
            if not NJOB["laeuft"] and NJOB["fehler"]:
                raise Fehler(502, NJOB["fehler"])
        db = anstiege_db()                       # Momentaufnahme: der Aufbau kann parallel die naechste Stufe ablegen
        g = db["gebiet"]
        stand(0.1, "Planung wird vorbereitet …")
        netz = netz_laden(kacheln_um(g["lat"], g["lon"], g["radius"]))
        with MEMLOCK:
            sch = (modus, o["haupt"])
            pl = MEM["planer"].get(sch)
            if pl is None or pl.n is not netz:
                pl = MEM["planer"][sch] = Planer(netz, modus, o["haupt"])
        pl.anstiege_zuordnen(db["anstiege"])
        hinweise = []
        try:
            rs = min(g["radius"], bedarf + 3, 45)      # TomTom erlaubt begrenzte Ausschnitte; nur der Bereich der Tour zaehlt
            dl, dk = rs / 111.2, rs / (111.2 * math.cos(math.radians(lat)))
            pl.sperrungen_setzen(baustellen(lat - dl, lon - dk, lat + dl, lon + dk)["features"] if key("tomtom_api_key") else [])
        except Fehler as e:
            hinweise.append("Sperrungen nicht geladen: " + kurz(e))
        pl.zonen_setzen(o["zonen"])
        pl.gefahren_setzen(fahrten_zellen())
        routen, info = pl.planen(lon, lat, km, hm, ende, o, lambda f, t: stand(0.15 + 0.85 * f, t))
        if info.get("hinweis"):
            hinweise.append(info.pop("hinweis"))
        info.update(dauer_s=round(time.time() - t0, 1), hinweise=hinweise)
        PJOB.update(anteil=1.0, text="%d Vorschläge in %.0f s" % (len(routen), time.time() - t0), ergebnis={"routen": routen, "info": info})
        pl_log = lies_json(os.path.join(DATA, "planlog4.json"), [])
        pl_log = (pl_log if isinstance(pl_log, list) else [])[-19:] + [{
            "zeit": time.strftime("%Y-%m-%d %H:%M"), "ziel": {"km": km, "hm": hm, "modus": modus, "ab": bool(ende)},
            "optionen": {k: v for k, v in o.items() if k not in ("zonen",)}, "info": info,
            "routen": [{k: r[k] for k in ("km", "hm", "doppelt", "wende", "form", "richtung", "sperrung_m", "wind")} for r in routen]}]
        schreibe(os.path.join(DATA, "planlog4.json"), jdump(pl_log))
    _job(PJOB, fn)


def anstiege_liste(modus, bbox=None):
    grenze = MODI.get(modus, 1)
    gefahren = fahrten_zellen()
    out = []
    for c in anstiege_db()["anstiege"]:
        if c["kl"] > grenze:
            continue
        if bbox and not any(bbox[0] <= y <= bbox[2] and bbox[1] <= x <= bbox[3] for x, y in (c["linie"][0], c["linie"][-1])):
            continue
        d = {k: v for k, v in c.items() if k not in ("e", "kanten")}
        lin = c["linie"]
        d["gefahren"] = bool(gefahren) and sum(_zelle(x, y) in gefahren for x, y in lin) >= 0.7 * len(lin)
        out.append(d)
    return out


# ------------------------------------------------------------------ HTTP
STATIC = {"/": "index.html", "/index.html": "index.html"}
TYPEN = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8",
         ".png": "image/png", ".woff2": "font/woff2", ".svg": "image/svg+xml", ".ico": "image/x-icon", ".json": "application/json"}
SRV = {}


def status():
    db = anstiege_db()
    fahrten_zellen()
    return {"version": VERSION, "datenordner": HOME, "programmordner": APP, "desktop": INFO["desktop"],
            "schluessel": {"tomtom": bool(key("tomtom_api_key")), "maptiler": bool(key("maptiler_api_key")), "rwgps": rw_ok()},
            "konfig": KONFIG,
            "nutzung": dict(USAGE), "job": {"netz": NJOB, "plan": {k: v for k, v in PJOB.items() if k != "ergebnis"}}, "anstiege": len(db["anstiege"]),
            "gebiet": db.get("gebiet"), "stand": db.get("stand"), "tempo": FAHRTEN.get("tempo"), "overpass": dict(OV_STAT),
            "dgm": {k: v for k, v in DGM_STAT.items() if k in ("ok", "leer", "fehler")},
            "daten": dict(GEHOSTET.info, quelle=GEHOSTET.url(), gebiet_quelle=db.get("quelle", "lokal"), gebiet_stand=db.get("daten_stand"))}


class H(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "Rennradplaner/" + VERSION

    def log_message(self, fmt, *args):
        pass

    def send(self, code, data, ctype="application/json; charset=utf-8", extra=None):
        if isinstance(data, (dict, list)):
            data = jdump(data)
        elif isinstance(data, str):
            data = data.encode()
        try:
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("X-Content-Type-Options", "nosniff")
            for k, v in dict({"Cache-Control": "no-store"}, **(extra or {})).items():
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(data)
        except OSError:
            pass

    def err(self, code, msg):
        self.send(code, {"error": {"message": str(msg)}})

    def lokal(self):
        host = self.headers.get("Host", "").rsplit(":", 1)[0].lower()
        origin = self.headers.get("Origin", "")
        return host in ("127.0.0.1", "localhost") and origin in ("", ORIGIN, "http://localhost:%d" % PORT)

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > 30_000_000:
            raise Fehler(413, "Daten zu groß")
        return self.rfile.read(n) if n else b""

    def statisch(self, p):
        name = STATIC.get(p) or p.lstrip("/")
        pfad = os.path.normpath(os.path.join(APP, name))
        if not pfad.startswith(APP + os.sep) or not os.path.isfile(pfad):
            return self.err(404, "Nicht gefunden")
        with open(pfad, "rb") as f:
            self.send(200, f.read(), TYPEN.get(os.path.splitext(pfad)[1], "application/octet-stream"),
                      {"Cache-Control": "no-cache" if name == "index.html" else "max-age=86400"})

    def do_GET(self):
        if not self.lokal():
            return self.err(403, "Nur lokal erlaubt")
        t = up.urlsplit(self.path)
        p, q = t.path, up.parse_qs(t.query)
        a = lambda n, d="": q.get(n, [d])[0]
        f = lambda n: float(a(n))
        try:
            if p in STATIC or p.startswith("/lib/"):
                return self.statisch(p)
            if p == "/api/status":
                return self.send(200, status())
            if p == "/api/job":
                return self.send(200, {"netz": NJOB, "plan": PJOB})
            if p == "/api/anstiege":
                bb = [float(x) for x in a("bbox").split(",")] if a("bbox") else None
                return self.send(200, {"anstiege": anstiege_liste(a("modus", "strasse"), bb), "stand": anstiege_db().get("stand")})
            if p == "/api/diagnose":
                return self.send(200, diagnose(f("lat"), f("lon")))
            if p.startswith("/api/anstieg/"):
                c = next((c for c in anstiege_db()["anstiege"] if c["id"] == p.rsplit("/", 1)[1]), None)
                if not c:
                    return self.err(404, "Anstieg nicht gefunden")
                d = {k: v for k, v in c.items() if k != "kanten"}
                try:
                    lg = leistung()
                    d["eigen"] = {"befahrungen": lg["je_id"].get(c["id"], [])[:5], "anzahl": len(lg["je_id"].get(c["id"], [])),
                                  "prognose": prognose(c, lg["modell"])}
                except Exception as e:
                    log("!  Leistung: %s" % kurz(e, 200))
                return self.send(200, d)
            if p == "/api/leistung":
                lg = leistung()
                return self.send(200, {"modell": lg["modell"], "bestzeiten": {k: v[0]["dauer_s"] for k, v in lg["je_id"].items()}})
            if p == "/api/ort":
                return self.send(200, {"orte": ortssuche(a("q")[:200], a("lat"), a("lon"))})
            if p == "/api/ortsname":
                return self.send(200, ortsname(f("lat"), f("lon")))
            if p == "/api/wetter":
                b, hit = wetter(f("lat"), f("lon"))
                return self.send(200, b, extra={"X-Cache": "hit" if hit else "miss"})
            if p == "/api/baustellen":
                s, w, n, e = (float(x) for x in a("bbox").split(","))
                return self.send(200, baustellen(s, w, n, e))
            if p == "/api/maptiler":
                return self.send(200, mt_pruefen(a("stil", "streets-v2-light"), a("neu") == "1"))
            if p.startswith("/api/mt/"):
                b, hit = mt_holen(up.unquote(p[8:]), t.query)
                typ = "application/json" if p.endswith(".json") else "application/x-protobuf" if p.endswith(".pbf") else \
                      "image/png" if p.endswith(".png") else "image/jpeg" if p.endswith((".jpg", ".jpeg")) else "image/webp" if p.endswith(".webp") else "application/octet-stream"
                return self.send(200, b, typ, {"Cache-Control": "private, max-age=86400", "X-Cache": "hit" if hit else "miss"})
            if p == "/api/fahrten":
                fahrten_zellen()
                r = lies_json(os.path.join(DATA, "rides.json"), [])
                r = fahrten_bereinigen(r if isinstance(r, list) else [])
                liste = [{k: v for k, v in x.items() if k != "c"} for x in r]
                return self.send(200, {"fahrten": liste[:int(a("max", "10"))], "tempo": FAHRTEN.get("tempo")})
            if p.startswith("/api/fahrt/"):
                tid = _rw_id(p.rsplit("/", 1)[1])
                if tid is None:
                    return self.err(404, "Fahrt ohne Ride-with-GPS-ID")
                d = dict(fahrt_details(tid))
                d["anstiege"] = fahrt_anstiege(d)
                d.pop("_pt", None)
                return self.send(200, d)
            if p.startswith("/api/store/"):
                name = p.rsplit("/", 1)[1]
                if name not in STORES:
                    return self.err(404, "Unbekannter Datenspeicher")
                pfad = os.path.join(DATA, name + ".json")
                if not os.path.exists(pfad):
                    return self.send(200, b"null")
                with open(pfad, "rb") as fh:
                    return self.send(200, fh.read())
            if p == "/api/protokoll":
                try:
                    with open(LOG, encoding="utf-8", errors="replace") as fh:
                        z = fh.read().splitlines()[-200:]
                except OSError:
                    z = []
                pl = lies_json(os.path.join(DATA, "planlog4.json"), [])
                txt = "\n".join(["Rennradplaner %s, %s" % (VERSION, time.strftime("%Y-%m-%d %H:%M")), "", "STATUS", jdump(status()).decode(), "",
                                 "PLANUNGEN"] + [json.dumps(x, ensure_ascii=False) for x in (pl if isinstance(pl, list) else [])] + ["", "START.LOG"] + z)
                for k in ("tomtom_api_key", "maptiler_api_key", "rwgps_api_key", "rwgps_auth_token"):
                    if len(key(k)) > 6:
                        txt = txt.replace(key(k), key(k)[:3] + "…")
                return self.send(200, txt, "text/plain; charset=utf-8")
            return self.err(404, "Unbekannte Adresse")
        except Fehler as e:
            return self.err(e.code if 400 <= e.code < 600 else 502, e)
        except (ValueError, KeyError, IndexError) as e:
            return self.err(400, "Ungültige Anfrage: %s" % kurz(e))
        except Exception as e:
            log("!  GET %s: %s" % (p, e))
            return self.err(500, kurz(e))

    def do_POST(self):
        if not self.lokal() or self.headers.get("X-Planer") != "1":
            return self.err(403, "Nur lokal erlaubt")
        p = up.urlsplit(self.path).path
        try:
            j = json.loads(self.body() or b"{}")
            if p == "/api/netz/aufbauen":
                if NJOB["laeuft"]:
                    return self.err(409, "Gebiet wird bereits geladen: " + NJOB["text"])
                netz_job(float(j["lat"]), float(j["lon"]), _zahl(j.get("radius"), 10, 70, 30))
                return self.send(200, NJOB)
            if p == "/api/planen":
                if PJOB["laeuft"]:
                    return self.err(409, "Es läuft bereits eine Planung: " + PJOB["text"])
                plan_job(j)
                return self.send(200, {k: v for k, v in PJOB.items() if k != "ergebnis"})
            if p == "/api/fahrten/abgleich":
                return self.send(200, fahrten_abgleich(int(_zahl(j.get("anzahl"), 1, 30, 10))))
            if p == "/api/rwgps/route":
                return self.send(200, rw_route(str(j.get("name") or "Rennradplaner"), str(j["gpx"])))
            if p == "/api/config":
                erlaubt = ("maptiler_api_key", "tomtom_api_key", "rwgps_api_key", "rwgps_auth_token")
                neu = {k: str(v).strip() for k, v in j.items() if k in erlaubt and isinstance(v, str)}
                if not neu:
                    raise Fehler(400, "Keine gültigen Schlüssel")
                pfad = os.path.join(HOME, "config.json")
                c = lies_json(pfad, {})
                c = c if isinstance(c, dict) else {}
                c.update(neu)
                schreibe(pfad, json.dumps(c, ensure_ascii=False, indent=2).encode())
                CFG.update(_normal(neu))
                MT.update(ok=None, kopf=None)
                return self.send(200, {"ok": True, "gespeichert": sorted(neu)})
            if p == "/api/log":
                log("   Seite: " + kurz(str(j.get("text", "")), 800))
                return self.send(200, {"ok": True})
            if p == "/api/shutdown":
                self.send(200, {"ok": True})
                threading.Thread(target=SRV["s"].shutdown, daemon=True).start()
                return
            return self.err(404, "Unbekannte Adresse")
        except Fehler as e:
            return self.err(e.code if 400 <= e.code < 600 else 502, e)
        except (ValueError, KeyError, TypeError) as e:
            return self.err(400, "Ungültige Anfrage: %s" % kurz(e))
        except Exception as e:
            log("!  POST %s: %s" % (p, e))
            return self.err(500, kurz(e))

    def do_PUT(self):
        if not self.lokal() or self.headers.get("X-Planer") != "1":
            return self.err(403, "Nur lokal erlaubt")
        p = up.urlsplit(self.path).path
        try:
            name = p.rsplit("/", 1)[1]
            if not p.startswith("/api/store/") or name not in STORES:
                return self.err(404, "Unbekannter Datenspeicher")
            b = self.body()
            json.loads(b)
            pfad = os.path.join(DATA, name + ".json")
            if os.path.exists(pfad):
                sich = os.path.join(DATA, "sicherung", "%s-%s.json" % (name, time.strftime("%Y%m%d")))
                if not os.path.exists(sich):
                    os.makedirs(os.path.dirname(sich), exist_ok=True)
                    shutil.copyfile(pfad, sich)
            schreibe(pfad, b)
            return self.send(200, {"ok": True})
        except Fehler as e:
            return self.err(e.code, e)
        except ValueError as e:
            return self.err(400, "Kein gültiges JSON: %s" % kurz(e))


class Server(http.server.ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = not WIN


# ------------------------------------------------------------------ Start, Port, Desktop-Symbol (Windows)
def port_frei(port):
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=0.4):
            return False
    except OSError:
        return True


def alte_version_beenden():
    try:
        with ur.urlopen(ORIGIN + "/api/status", timeout=2) as r:
            if json.load(r).get("version") == VERSION:
                return "gleich"
    except Exception:
        pass
    log("-> Andere Planer-Version auf Port %d wird beendet." % PORT)
    try:
        ur.urlopen(ur.Request(ORIGIN + "/api/shutdown", data=b"{}", method="POST",
                              headers={"X-Planer": "1", "Origin": ORIGIN, "Content-Type": "application/json"}), timeout=3)
    except Exception:
        pass
    for _ in range(20):
        if port_frei(PORT):
            return "frei"
        time.sleep(0.25)
    if WIN:
        try:
            out = subprocess.check_output(["netstat", "-ano", "-p", "TCP"], creationflags=NOWIN, text=True, errors="replace")
            for z in out.splitlines():
                t = z.split()
                if len(t) >= 5 and t[1].endswith(":%d" % PORT) and t[3].upper() in ("LISTENING", "ABHÖREN", "ABHOEREN"):
                    subprocess.call(["taskkill", "/PID", t[4], "/F"], creationflags=NOWIN)
            time.sleep(1)
        except Exception as e:
            log("   Alter Prozess nicht beendet: %s" % e)
    return "frei" if port_frei(PORT) else "belegt"


VBS_START = '''Set sh = CreateObject("WScript.Shell")
Set fs = CreateObject("Scripting.FileSystemObject")
d = fs.GetParentFolderName(WScript.ScriptFullName)
sh.CurrentDirectory = d
sh.Run Chr(34) & d & "\\Rennradplaner 4 starten.bat" & Chr(34), 0, False
ok = False
For i = 1 To 30
  WScript.Sleep 1000
  On Error Resume Next
  Set x = CreateObject("MSXML2.XMLHTTP")
  x.Open "GET", "http://127.0.0.1:8765/api/status", False
  x.Send
  If Err.Number = 0 Then
    If x.Status = 200 Then ok = True
  End If
  On Error GoTo 0
  If ok Then Exit For
Next
If Not ok Then
  If MsgBox("Der Rennradplaner ist nach 30 Sekunden nicht gestartet." & vbCrLf & vbCrLf & "Soll die Diagnose mit sichtbarem Fenster starten? Die Fehlermeldung dort bitte abfotografieren oder kopieren.", vbYesNo + vbExclamation, "Rennradplaner") = vbYes Then
    sh.Run Chr(34) & d & "\\Rennradplaner 4 Diagnose.bat" & Chr(34), 1, False
  End If
End If
'''


def desktop_symbol():
    if not WIN:
        INFO["desktop"] = "nur unter Windows"
        return
    vbs = os.path.join(APP, "Rennradplaner4.vbs")
    try:
        with open(vbs, "w", encoding="utf-8") as f:
            f.write(VBS_START)
    except OSError as e:
        INFO["desktop"] = "Startskript nicht schreibbar: %s" % e
        log("!  " + INFO["desktop"])
        return
    ico = os.path.join(APP, "rennradplaner.ico")
    wscript = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "wscript.exe")
    fehler = []
    try:
        desk = subprocess.check_output(["powershell.exe", "-NoProfile", "-Command", "[Environment]::GetFolderPath('Desktop')"],
                                       creationflags=NOWIN, text=True, timeout=20).strip()
    except Exception:
        desk = ""
    if not desk or not os.path.isdir(desk):
        cands = [os.path.join(os.environ.get("OneDrive", ""), "Desktop"), os.path.join(os.path.expanduser("~"), "Desktop")]
        desk = next((c for c in cands if os.path.isdir(c)), "")
    if not desk:
        INFO["desktop"] = "Desktop-Ordner nicht gefunden"
        log("!  " + INFO["desktop"])
        return
    lnk = os.path.join(desk, "Rennradplaner 4.lnk")
    q = lambda s: s.replace('"', '""')
    mk = ('Set s = CreateObject("WScript.Shell").CreateShortcut("%s")\ns.TargetPath = "%s"\ns.Arguments = """%s"""\n'
          's.WorkingDirectory = "%s"\ns.IconLocation = "%s,0"\ns.Description = "Rennrad-Routenplaner"\ns.Save\n') % (q(lnk), q(wscript), q(vbs), q(APP), q(ico))
    try:
        tmp = os.path.join(tempfile.gettempdir(), "rennradplaner_symbol.vbs")
        with open(tmp, "w", encoding="utf-16") as f:
            f.write(mk)
        subprocess.check_call(["cscript.exe", "//nologo", tmp], creationflags=NOWIN, timeout=30)
    except Exception as e:
        fehler.append("VBScript: %s" % e)
    if not os.path.exists(lnk):
        ps = ("$s=(New-Object -ComObject WScript.Shell).CreateShortcut('{l}');$s.TargetPath='{t}';$s.Arguments='\"{a}\"';"
              "$s.WorkingDirectory='{w}';$s.IconLocation='{i},0';$s.Save()").format(
            l=lnk.replace("'", "''"), t=wscript.replace("'", "''"), a=vbs.replace("'", "''"), w=APP.replace("'", "''"), i=ico.replace("'", "''"))
        try:
            subprocess.check_call(["powershell.exe", "-NoProfile", "-Command", ps], creationflags=NOWIN, timeout=30)
        except Exception as e:
            fehler.append("PowerShell: %s" % e)
    if os.path.exists(lnk):
        INFO["desktop"] = "angelegt: " + lnk
        log("   Desktop-Symbol: " + lnk)
    else:
        INFO["desktop"] = "nicht angelegt (%s). Ersatz: Rechtsklick auf Rennradplaner4.vbs > Senden an > Desktop" % "; ".join(fehler)
        log("!  Desktop-Symbol " + INFO["desktop"])


def aufraeumen():
    """Kacheln frueherer Netzformate (k*.json.gz, 0,2 Grad) loeschen; sie werden nicht mehr gelesen."""
    n = 0
    for f in os.listdir(NETZ):
        if re.match(r"^k-?\d+_-?\d+\.json\.gz$", f):
            try:
                os.remove(os.path.join(NETZ, f))
                n += 1
            except OSError:
                pass
    if n:
        log("   %d alte Netzkacheln entfernt." % n)


import gehostet as _gehostet
GEHOSTET = _gehostet.einrichten(sys.modules[__name__])


def main():
    log("== Rennradplaner %s startet (Programm: %s, Daten: %s)" % (VERSION, APP, HOME))
    aufraeumen()
    for q in KONFIG["quellen"]:
        log("   Konfiguration: %s -> %s" % (q["pfad"], ", ".join(q["schluessel"]) or "keine Schlüssel"))
    for f in KONFIG["fehler"]:
        log("!  Konfiguration: " + f)
    if not key("maptiler_api_key"):
        log("!  Kein MapTiler-Schlüssel gefunden. Unter System eintragen oder config.json in den Programmordner legen.")
    zustand = "frei" if port_frei(PORT) else alte_version_beenden()
    if zustand == "gleich":
        webbrowser.open(ORIGIN + "/")
        return
    if zustand == "belegt":
        log("!  Port %d ist belegt und konnte nicht freigegeben werden. Python-Prozess im Task-Manager beenden." % PORT)
        return
    try:
        srv = Server(("127.0.0.1", PORT), H)
    except OSError as e:
        log("!  Port %d nicht nutzbar (%s)." % (PORT, e))
        return
    SRV["s"] = srv
    if os.path.exists(os.path.join(APP, "rennradplaner.ico")):
        threading.Thread(target=desktop_symbol, daemon=True).start()
    else:
        INFO["desktop"] = "rennradplaner.ico fehlt im Programmordner, kein Symbol angelegt"
    if "--kein-browser" not in sys.argv:
        threading.Timer(0.8, lambda: webbrowser.open(ORIGIN + "/")).start()
    threading.Thread(target=anstiege_nachbessern, daemon=True).start()
    threading.Thread(target=GEHOSTET.aktualisieren, daemon=True).start()
    log("   Planer läuft: %s/" % ORIGIN)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
        log("== Planer beendet.")


if __name__ == "__main__":
    if WIN and sys.executable.lower().endswith("pythonw.exe"):
        sys.stdout = sys.stderr = open(os.devnull, "w")
    try:
        main()
    except Exception:
        import traceback
        txt = traceback.format_exc()
        try:
            log("!! Absturz beim Start:\n" + txt)
        except Exception:
            pass
        if WIN:
            try:
                import ctypes
                ctypes.windll.user32.MessageBoxW(None, "Der Rennradplaner konnte nicht starten.\n\n%s\n\nDetails: %s" % (txt.strip().splitlines()[-1], LOG), "Rennradplaner", 0x10)
            except Exception:
                pass
        raise
