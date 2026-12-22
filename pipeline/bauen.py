"""Baut die gehosteten Daten fuer den Rennradplaner (laeuft in GitHub Actions, lokal ebenfalls moeglich).

Nutzt exakt den Code des Planers (programm/launcher.py), damit Netzformat und Anstiegserkennung identisch sind.
Ergebnis in ./ausgabe: s_<id>.zip je Sektor (0,5 x 0,5 Grad) und manifest.json.
Aufruf: python pipeline/bauen.py [lat lon radius_km]
"""
import hashlib, io, json, math, os, sys, time, zipfile

WURZEL = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("RENNRAD_DATEN", os.path.join(WURZEL, "arbeit"))
sys.path.insert(0, os.path.join(WURZEL, "programm"))
import launcher as L  # noqa: E402

L.GEHOSTET.aufbauen = lambda *a, **k: False            # hier selbst bauen, nicht herunterladen
LAT, LON, RADIUS = (float(x) for x in (sys.argv[1:4] if len(sys.argv) >= 4 else (52.2645, 7.9805, 120)))
SG = 0.5
AUS = os.path.join(WURZEL, "ausgabe")


def melde(f, t):
    print("%5.1f %%  %s" % (100 * f, t), flush=True)


def main():
    t0 = time.time()
    os.makedirs(AUS, exist_ok=True)
    kac = L.kacheln_um(LAT, LON, RADIUS)
    print("Kacheln: %d" % len(kac), flush=True)
    L.kacheln_laden(kac, LAT, LON, lambda f, t: melde(f / len(kac) * 0.6, t))
    dl, dk = RADIUS / 111.2, RADIUS / (111.2 * math.cos(math.radians(LAT)))
    melde(0.6, "Geländehöhen")
    L.ter_vorladen(LAT - dl, LON - dk, LAT + dl, LON + dk)
    netz = L.Netz([d for d in (L.kachel_lesen(i, k) for i, k in kac) if d])
    anstiege = L.anstiege_berechnen(netz, lambda f, t: melde(0.7 + 0.25 * f, t))
    print("Anstiege: %d" % len(anstiege), flush=True)

    def sid(lat, lon):
        return "%d_%d" % (math.floor(lat / SG), math.floor(lon / SG))
    sek = {}
    for i, k in kac:
        p = L._kpfad(i, k)
        if os.path.exists(p):
            sek.setdefault(sid((i + 0.5) * L.KG, (k + 0.5) * L.KG), {"netz": [], "an": []})["netz"].append(p)
    for c in anstiege:
        lon, lat = c["linie"][0]
        sek.setdefault(sid(lat, lon), {"netz": [], "an": []})["an"].append(c)
    stand = time.strftime("%Y-%m-%d")
    liste = []
    for s_id in sorted(sek):
        a, b = (int(x) for x in s_id.split("_"))
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as z:          # Kacheln sind bereits gzip
            for p in sorted(sek[s_id]["netz"]):
                z.writestr(zipfile.ZipInfo("netz/" + os.path.basename(p), (2020, 1, 1, 0, 0, 0)), open(p, "rb").read())
            gz = L.gzip.compress(json.dumps({"anstiege": sek[s_id]["an"]}, separators=(",", ":")).encode(), mtime=0)
            z.writestr(zipfile.ZipInfo("anstiege.json.gz", (2020, 1, 1, 0, 0, 0)), gz)
        roh = buf.getvalue()
        datei = "s_%s.zip" % s_id.replace("-", "m")
        open(os.path.join(AUS, datei), "wb").write(roh)
        liste.append({"id": s_id, "s": a * SG, "n": (a + 1) * SG, "w": b * SG, "e": (b + 1) * SG, "datei": datei,
                      "sha256": hashlib.sha256(roh).hexdigest(), "bytes": len(roh), "anstiege": len(sek[s_id]["an"])})
    m = {"format": 1, "stand": stand, "netz_v": L.NETZ_V, "an_v": L.AN_V, "kg": L.KG, "mitte": [LAT, LON],
         "radius_km": RADIUS, "planer": L.VERSION, "sektoren": liste}
    open(os.path.join(AUS, "manifest.json"), "w").write(json.dumps(m, indent=1))
    open(os.path.join(WURZEL, "daten-stand.txt"), "w").write("%s  %d Sektoren, %d Anstiege, %.0f MB, %.0f min\n" % (
        stand, len(liste), len(anstiege), sum(x["bytes"] for x in liste) / 1e6, (time.time() - t0) / 60))
    print(open(os.path.join(WURZEL, "daten-stand.txt")).read())


if __name__ == "__main__":
    main()
