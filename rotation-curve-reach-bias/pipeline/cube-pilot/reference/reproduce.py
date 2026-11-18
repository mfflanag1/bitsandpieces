"""Rebuild same-cube reference contrasts and, optionally, recover plotted geometry."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET
import zipfile

import numpy as np


HERE = Path(__file__).resolve().parent
LANE = HERE.parents[1]
GALAXIES = ["DDO154", "DDO168"]
INCLINATIONS = {"DDO154": 67.9, "DDO168": 62.0}
ARCHIVE = HERE / "finalrot.zip"
ARCHIVE_SHA = "d4c456c65801f65742a6c5b2b377cbd7c05b30db1acca75523554d0b98ce2285"
PDF_SHA = "ad536be07bb0ad935d074e10a710b7264aa1250a9743021063ab4bb7653a2b62"
COLUMNS = ["galaxy", "endpoint_convention", "velocity_column", "full_arcsec",
           "short_arcsec", "full_rise", "short_rise", "short_minus_full",
           "se_full_independent_rings", "se_short_independent_rings",
           "se_short_minus_full_independent_rings"]


def rise_and_gradient(radius, radii, velocity):
    # The interpolation coefficients sum to one at each endpoint.
    basis = np.eye(len(radii))
    upper = np.array([np.interp(radius, radii, v) for v in basis])
    lower = np.array([np.interp(radius / 2, radii, v) for v in basis])
    numerator = upper @ velocity
    denominator = lower @ velocity
    gradient = upper / denominator - lower * numerator / denominator**2
    return numerator / denominator - 1, gradient


def reference_contrasts():
    with (LANE / "galaxies/paired_curves.csv").open() as stream:
        sparc = {row["galaxy"]: row for row in csv.DictReader(stream)}
    master = (LANE / "galaxies/data/SPARC_Lelli2016c.mrt").read_text().splitlines()
    distances = {row.split()[0]: float(row.split()[2]) for row in master
                 if row.split() and row.split()[0] in GALAXIES}
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError("The Iorio release archive has changed")
    records = []
    with zipfile.ZipFile(ARCHIVE) as archive:
        for name in GALAXIES:
            filename = f"{name.lower()}_onlinetab.txt"
            (HERE / filename).write_bytes(archive.read("finalrot/" + filename))
            table = np.loadtxt(HERE / filename)
            radii = table[:, 0]
            original = radii[-1]
            truncated = np.max(radii[4 * radii <= 3 * original])
            arcsec_per_kpc = np.rad2deg(1. / (distances[name] * 1000)) * 3600
            cuts = [("Iorio rings", original, truncated),
                    ("SPARC angular endpoints",
                     float(sparc[name]["r_full_kpc"]) * arcsec_per_kpc,
                     float(sparc[name]["r_short_kpc"]) * arcsec_per_kpc)]
            for kind, full, short in cuts:
                if short / 2 < radii[0] or full > radii[-1]:
                    raise ValueError("Reference interpolation needs extrapolation")
                for col, label in [(2, "Vrot"), (6, "Vcirc")]:
                    v = table[:, col]
                    sig = table[:, col+1]
                    a, da = rise_and_gradient(full, radii, v)
                    b, db = rise_and_gradient(short, radii, v)
                    errors = [np.linalg.norm(g * sig) for g in (da, db, db-da)]
                    records.append([name, kind, label, full, short, a, b, b-a, *errors])
    with (HERE / "reference_contrasts.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(COLUMNS)
        writer.writerows(records)


def recover_geometry(pdf):
    # The papers' right PA axes have ticks at these SVG plot coordinates. The
    # radius grid is exactly equally spaced, one 15 arcsec step per vertex.
    panels = [
        ("DDO154", 22, 26, 559.458, 649.692, 200, 260),
        ("DDO168", 23, 15, 568.052, 649.418, 260, 330),
    ]
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != PDF_SHA:
        raise ValueError("Use the arXiv PDF specified in README.md")
    with tempfile.TemporaryDirectory() as temp:
        for name, page, rings, ylo, yhi, pa_lo, pa_hi in panels:
            svg = Path(temp) / "panel.svg"
            subprocess.run(["pdftocairo", "-f", str(page), "-l", str(page), "-svg",
                            str(pdf), str(svg)], check=True)
            matches = []
            for elem in ET.parse(svg).iter():
                if elem.get("stroke") != "rgb(100%, 0%, 0%)" or "stroke-dasharray" in elem.attrib:
                    continue
                d = elem.get("d", "")
                coords = np.array([float(t) for t in re.findall(r"-?\d+(?:\.\d+)?", d)]).reshape(-1,2)
                if len(coords) < 4:
                    continue
                if 360 < coords[0,0] < 375 and 590 < coords[0,1] < 620 and (np.diff(coords[:,0]) > 0).all():
                    matches.append(coords)
            if len(matches) != 1:
                raise ValueError("Ambiguous solid fitted PA line")
            xy = matches[0]
            # Cairo combines consecutive collinear horizontal line segments in DDO154.
            index = np.rint((xy[:,0]-xy[0,0]) / (xy[-1,0]-xy[0,0]) * (rings-1)).astype(int)
            yy = np.interp(np.arange(rings), index, xy[:,1])
            angles = np.round(pa_lo + (pa_hi-pa_lo) * (yy-ylo) / (yhi-ylo), 2)
            with (HERE / f"{name}_geometry.csv").open("w", newline="") as stream:
                writer = csv.writer(stream)
                writer.writerow(["radius_arcsec","inclination_deg","pa_receding_deg"])
                writer.writerows(zip(15*np.arange(1,rings+1), [INCLINATIONS[name]]*rings, angles))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geometry-pdf", type=Path, help="re-extract the PA profiles from arXiv figures 14 and 15")
    args = parser.parse_args()
    reference_contrasts()
    if args.geometry_pdf:
        recover_geometry(args.geometry_pdf)
