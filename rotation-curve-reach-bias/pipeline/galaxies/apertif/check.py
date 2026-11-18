"""Apply the SPARC depth experiment to published Apertif H I ring fits (A&A 714 A250)."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import csv
import hashlib
from io import StringIO
import json
from pathlib import Path
from random import Random
from statistics import median
import subprocess
from urllib.parse import urlencode


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
ENDPOINT = "https://vizier.cfa.harvard.edu/viz-bin/asu-tsv"
FIELDS = {
    "galaxies": "AWES,AccepFlag,Nrings,Inter,EdgeOn,IncKin",
    "kinem": "AWES,rad-arcsec,Vcirc,e_Vcirc,Vrot",
}
RELEASE = {
    "galaxies": (568, "95c8e08ffa006df5c325d1ec14f132d0f14c8dd707ab640b65d721bd50d3167d"),
    "kinem": (2553, "424d39bc99d5c11f109bea9772dc6c4fbc3cff0cd051d31d4d536d298bc3e9c6"),
}


def archive_url(table, fields):
    return ENDPOINT + "?" + urlencode({
        "-source": "J/A+A/714/A250/" + table,
        "-out": fields, "-out.max": "unlimited",
    })


def fetch(table, fields):
    raw = subprocess.check_output(
        ["curl", "-fLsS", "--max-time", "90", "--retry", "2", archive_url(table, fields)],
        text=True,
    )
    lines = [line for line in raw.splitlines() if line.strip() and not line.startswith("#")]
    if lines[0].split("\t") != fields.split(",") or not lines[2].startswith("---"):
        raise ValueError(f"Unexpected VizieR schema for {table}")
    # Retain release values without server timestamps, units and separator rows.
    records = [[cell.strip() for cell in line.split("\t")] for line in lines[3:]]
    if len(records) != RELEASE[table][0] or any(len(r) != len(fields.split(",")) for r in records):
        raise ValueError(f"Incomplete {table} response")
    stream = StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(fields.split(","))
    writer.writerows(sorted(records))
    payload = stream.getvalue().encode("ascii")
    verify(table, payload)
    (DATA / (table + ".tsv")).write_bytes(payload)


def verify(table, payload):
    if hashlib.sha256(payload).hexdigest() != RELEASE[table][1]:
        raise ValueError(f"{table} differs from the verified 2026-11-17 download")


def read_table(table):
    payload = (DATA / (table + ".tsv")).read_bytes()
    verify(table, payload)
    return list(csv.DictReader(StringIO(payload.decode("ascii")), delimiter="\t"))


def shape(points, speed):
    radii = [float(row["rad-arcsec"]) for row in points]
    mid = radii[-1] / 2
    if mid < radii[0]:
        return None
    i = bisect_left(radii, mid)
    if radii[i] == mid:
        vhalf = float(points[i][speed])
    else:
        weight = (mid - radii[i-1]) / (radii[i] - radii[i-1])
        vhalf = (1-weight)*float(points[i-1][speed]) + weight*float(points[i][speed])
    return float(points[-1][speed]) / vhalf - 1 if vhalf > 0 else None


def contrasts():
    galaxies = read_table("galaxies")
    rings = defaultdict(list)
    for ring in read_table("kinem"):
        rings[ring["AWES"]].append(ring)
    assert len(galaxies) == len(rings) == 568
    counts = Counter()
    result = []
    for galaxy in galaxies:
        pts = sorted(rings[galaxy["AWES"]], key=lambda row: float(row["rad-arcsec"]))
        radii = [float(r["rad-arcsec"]) for r in pts]
        assert len(set(radii)) == len(pts) == int(galaxy["Nrings"])
        counts["release"] += 1
        if galaxy["AccepFlag"] not in {"1", "2"} or galaxy["Inter"] != "0" or galaxy["EdgeOn"] != "0":
            continue
        counts["noninteracting_standard_fit"] += 1
        if not 35 <= float(galaxy["IncKin"]) <= 80:
            continue
        counts["inclination"] += 1
        vmax = max(float(row["Vcirc"]) for row in pts)
        if not 40 <= vmax <= 100:
            continue
        counts["speed"] += 1
        if len(pts) < 5:
            continue
        counts["five_rings"] += 1
        # Release angular radii have one decimal place. Include exact boundary ties.
        radii_tenths = [round(r * 10) for r in radii]
        short = [row for r, row in zip(radii_tenths, pts) if 4*r <= 3*radii_tenths[-1]]
        if not short:
            continue
        full_q, short_q = shape(pts, "Vcirc"), shape(short, "Vcirc")
        full_rot, short_rot = shape(pts, "Vrot"), shape(short, "Vrot")
        if None in (full_q, short_q, full_rot, short_rot):
            continue
        counts["bracketed"] += 1
        result.append(dict(AWES=galaxy["AWES"], n_full=len(pts), n_short=len(short),
                           vmax_kms=vmax, r_full_arcsec=radii[-1],
                           r_short_arcsec=float(short[-1]["rad-arcsec"]),
                           q_full=full_q, q_short=short_q, dq=short_q-full_q,
                           dq_rotation_uncorrected=short_rot-full_rot))
    return counts, sorted(result, key=lambda r: r["AWES"])


def bootstrap(values):
    rng = Random(20261117)
    estimates = sorted(median(rng.choices(values, k=len(values))) for _ in range(20000))
    return median(values), estimates[499], estimates[19499]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="refresh the two frozen release tables")
    args = parser.parse_args()
    for table, fields in FIELDS.items():
        print(archive_url(table, fields))
        if args.fetch:
            fetch(table, fields)
    counts, rows = contrasts()
    with (HERE / "paired_curves.csv").open("w") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    measurements = {}
    for key in ["dq", "dq_rotation_uncorrected"]:
        values = [r[key] for r in rows]
        estimate, low, high = bootstrap(values)
        measurements[key] = dict(median=estimate, galaxy_bootstrap_95=[low, high],
                                 positive=sum(v > 0 for v in values))
    corrected_minus_raw = [r["dq"] - r["dq_rotation_uncorrected"] for r in rows]
    estimate, low, high = bootstrap(corrected_minus_raw)
    measurements["paired_pressure_effect_on_dq"] = dict(median=estimate, galaxy_bootstrap_95=[low, high])
    result = dict(cut_flow=dict(counts), measurements=measurements,
                  strongly_rising_full=sum(r["q_full"] > 0.5 for r in rows),
                  strongly_rising_short=sum(r["q_short"] > 0.5 for r in rows),
                  median_radius_ratio=median(r["r_short_arcsec"]/r["r_full_arcsec"] for r in rows),
                  eight_or_more_rings=sum(r["n_full"] >= 8 for r in rows),
                  sample_full_rings=sum(r["n_full"] for r in rows),
                  sample_short_rings=sum(r["n_short"] for r in rows),
                  bootstrap_replicates=20000, bootstrap_seed=20261117)
    output = json.dumps(result, indent=2) + "\n"
    (HERE / "summary.json").write_text(output)
    print(output, end="")
