"""Gehostete Daten fuer den Rennradplaner: fertige Netzkacheln und vorberechnete Anstiege aus dem GitHub-Release "daten".

Der Helfer laedt nur die Sektoren, die ein Gebiet braucht, und nur, wenn sie sich geaendert haben (SHA-256 aus manifest.json).
Fehlt die Quelle, ist sie nicht erreichbar, passt die Version nicht oder deckt sie das Gebiet nicht ab, liefert aufbauen()
False und der Planer arbeitet wie bisher mit Overpass. Eine andere Quelle laesst sich in config.json setzen:
    "daten_url": "https://github.com/<konto>/<repository>/releases/download/daten"
"""
import gzip
import hashlib
import io
import json
import math
import os
import threading
import time
import zipfile

FORMAT = 1
STANDARD_URL = "https://github.com/ybecker99-ux/crispy-journey/releases/download/daten"


class Gehostet:
    def __init__(self, L):
        self.L = L
        self.pfad = os.path.join(L.DATA, "gehostet")
        os.makedirs(self.pfad, exist_ok=True)
        self.stand_pfad = os.path.join(self.pfad, "stand.json")
        self.lock = threading.Lock()
        self.manifest_cache = (0.0, None)
        self.info = {"stand": None, "meldung": ""}

    def url(self):
        for p in (os.path.join(self.L.HOME, "config.json"), os.path.join(self.L.APP, "config.json")):
            try:
                v = (self.L._json_tolerant(p) or {}).get("daten_url")
            except Exception:
                v = None
            if isinstance(v, str) and v.strip().startswith("https://"):
                return v.strip().rstrip("/")
        return STANDARD_URL

    def _lokal(self):
        d = self.L.lies_json(self.stand_pfad, {})
        return d if isinstance(d, dict) else {}

    def manifest(self, neu=False):
        """manifest.json (6 h zwischengespeichert, bei Stoerung letzter bekannter Stand)."""
        u = self.url()
        t, m = self.manifest_cache
        if m and not neu and time.time() - t < 6 * 3600:
            return m
        try:
            _, body, _ = self.L.hole(u + "/manifest.json", timeout=30)
            m = json.loads(body)
            if m.get("format") != FORMAT:
                raise ValueError("Manifest-Format %s" % m.get("format"))
            self.L.schreibe(os.path.join(self.pfad, "manifest.json"), body)
        except Exception as e:
            self.info["meldung"] = "Datenquelle nicht erreichbar: %s" % self.L.kurz(e, 140)
            m = self.L.lies_json(os.path.join(self.pfad, "manifest.json"), None)
        if m:
            self.manifest_cache = (time.time(), m)
            self.info["stand"] = m.get("stand")
        return m

    def passt(self, m):
        return bool(m) and m.get("netz_v") == self.L.NETZ_V and m.get("an_v") == self.L.AN_V and abs(m.get("kg", 0) - self.L.KG) < 1e-9

    def deckt(self, m, lat, lon, radius):
        mla, mlo = m["mitte"]
        return self.L.hav(lon, lat, mlo, mla) / 1000 + radius <= m["radius_km"] - 1

    def sektoren(self, m, lat, lon, radius):
        dl, dk = radius / 111.2, radius / (111.2 * math.cos(math.radians(lat)))
        return [s for s in m["sektoren"] if s["s"] < lat + dl and s["n"] > lat - dl and s["w"] < lon + dk and s["e"] > lon - dk]

    def _sektor(self, s, lokal):
        if lokal.get(s["id"]) == s["sha256"] and os.path.exists(os.path.join(self.pfad, "a_%s.json.gz" % s["id"])):
            return False
        _, roh, _ = self.L.hole(self.url() + "/" + s["datei"], timeout=300)
        if hashlib.sha256(roh).hexdigest() != s["sha256"]:
            raise self.L.Fehler(502, "Sektor %s: Prüfsumme passt nicht (Daten werden gerade aktualisiert?)" % s["id"])
        with zipfile.ZipFile(io.BytesIO(roh)) as z:
            for n in z.namelist():
                if n.startswith("netz/") and n.endswith(".json.gz"):
                    self.L.schreibe(os.path.join(self.L.NETZ, os.path.basename(n)), z.read(n))
                elif n == "anstiege.json.gz":
                    self.L.schreibe(os.path.join(self.pfad, "a_%s.json.gz" % s["id"]), z.read(n))
        lokal[s["id"]] = s["sha256"]
        self.L.schreibe(self.stand_pfad, self.L.jdump(lokal))
        return True

    def aufbauen(self, lat, lon, radius, stand=lambda f, t: None):
        """Gebiet aus den gehosteten Daten bereitstellen. True = fertig, False = wie bisher (Overpass) aufbauen."""
        m = self.manifest()
        if not m:
            return False
        if not self.passt(m):
            self.info["meldung"] = "Gehostete Daten haben eine andere Version (Netz %s/%s, Anstiege %s/%s), Overpass wird genutzt" % (
                m.get("netz_v"), self.L.NETZ_V, m.get("an_v"), self.L.AN_V)
            return False
        if not self.deckt(m, lat, lon, radius):
            self.info["meldung"] = "Gebiet reicht über den gehosteten Umkreis hinaus, Overpass wird genutzt"
            return False
        with self.lock:
            ss, lokal, neu = self.sektoren(m, lat, lon, radius), self._lokal(), 0
            for n, s in enumerate(ss):
                stand(n / max(1, len(ss)) * 0.9, "Gehostete Daten: Sektor %d von %d" % (n + 1, len(ss)))
                try:
                    neu += self._sektor(s, lokal)
                except Exception as e:
                    self.info["meldung"] = self.L.kurz(e, 200)
                    self.L.log("!  Gehostete Daten: %s" % self.info["meldung"])
                    return False
            anstiege, gesehen = [], set()
            for s in ss:
                with gzip.open(os.path.join(self.pfad, "a_%s.json.gz" % s["id"]), "rt", encoding="utf-8") as f:
                    for c in json.load(f)["anstiege"]:
                        if c["id"] not in gesehen:
                            gesehen.add(c["id"]); anstiege.append(c)
            stand(0.95, "Gehostete Daten: Netz wird geladen …")
            kac = self.L.kacheln_um(lat, lon, radius)
            netz = self.L.Netz([d for d in (self.L.kachel_lesen(i, k) for i, k in kac) if d])
            daten = {"v": self.L.AN_V, "gebiet": {"lat": lat, "lon": lon, "radius": radius, "ziel": radius},
                     "stand": time.strftime("%Y-%m-%d %H:%M"), "cfg": self.L.CFG_AN, "anstiege": anstiege, "lz": 1,
                     "quelle": "gehostet", "daten_stand": m["stand"]}
            self.L.schreibe(self.L.AN_PFAD, self.L.jdump(daten))
            with self.L.MEMLOCK:
                self.L.AN["daten"] = daten
                self.L.MEM.update(kac=tuple(kac), netz=netz, planer={})
            self.info.update(meldung="", geladen=neu, sektoren=len(ss))
            self.L.log("   Gehostete Daten (%s): %d Sektoren, %d neu geladen, %d Anstiege" % (m["stand"], len(ss), neu, len(anstiege)))
            return True

    def aktualisieren(self):
        """Beim Start und danach alle 12 h: neuer Datenstand -> aktuelles Gebiet im Hintergrund auffrischen."""
        time.sleep(5)
        while True:
            try:
                m = self.manifest(neu=True)
                db = self.L.anstiege_db()
                g = db.get("gebiet")
                if self.passt(m) and g and db.get("daten_stand") != m["stand"] and not self.L.NJOB["laeuft"] \
                        and self.deckt(m, g["lat"], g["lon"], g["radius"]):
                    self.L.netz_job(g["lat"], g["lon"], g["radius"])
            except Exception as e:
                self.L.log("!  Datenaktualisierung: %s" % self.L.kurz(e, 200))
            time.sleep(12 * 3600)


def einrichten(L):
    return Gehostet(L)
