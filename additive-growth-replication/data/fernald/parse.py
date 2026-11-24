"""Convert archived quarterly Fernald business-sector TFP to vintage log levels.

Copied from the original G1 parser; only the paths changed (command-line
arguments instead of a fixed folder layout).

    python -I -B parse.py RAW_DIR OUT_DIR

RAW_DIR holds the workbooks fetched by fetch.py; manifest.csv (next to this
file) gives their names and SHA-256.  Writes OUT_DIR/g1_tfp_vintages.csv and
OUT_DIR/g1_tfp_archive_coverage.csv.  Expected sha256 of g1_tfp_vintages.csv:
9a2350aeb5f33380a1ef8bd2de36366c3214578e4c99b23208514f6d64736ab9.
"""
import argparse
import csv
import hashlib
import math
import re
from datetime import date
from pathlib import Path

import pandas as pd
from dateutil.parser import parse as parse_date

MANIFEST = Path(__file__).resolve().parent / "manifest.csv"
BASE = (1999, 4)
PRODUCTION = re.compile(r"produced\s+(?:on\s+)?([a-z]{3,9}\s+\d{1,2},?\s+\d{4}|"
                        r"\d{1,2}[-/ ](?:[a-z]{3,9}|\d{1,2})[-/ ]\d{4})", re.I)


def quarter(value):
    m = re.fullmatch(r"\.?((?:19|20)\d{2})[: ]?Q?([1-4])(?:\.0)?", str(value).strip(), re.I)
    return tuple(map(int, m.groups())) if m else None


def read_sheet(path):
    xls = pd.ExcelFile(path)
    name = next((s for s in xls.sheet_names if "quarter" in s.lower()), "Data")
    data = xls.parse(name, header=None)
    header_text = " ".join(str(v) for v in data.head(5).values.ravel()).lower()
    produced = PRODUCTION.search(header_text)
    if not produced:
        meta = xls.parse(xls.sheet_names[0], header=None, nrows=15)
        produced = PRODUCTION.search(" ".join(str(v) for v in meta.values.ravel()))
    assert produced, path
    label = "dtfp"
    if "2008.06.24" in path.name:
        label = "da"
        readme = xls.parse("Readme", header=None)
        assert any(r.iloc[1] == "da" and "growth in business sector tfp" in str(r.iloc[0]).lower()
                   for _, r in readme.iterrows())
        unit = "legacy da identity; dLP corroborated against 2009 archive"
    else:
        assert "annual rate" in header_text and "400" in header_text and "natural log" in header_text, path
        unit = "quarterly sheet explicitly states 400 times log change"
    for pos, row in data.head(8).iterrows():
        cells = [str(v).strip().lower() for v in row]
        if label in cells:
            col = cells.index(label)
            break
    else:
        raise AssertionError(f"Missing {label} in {path}")
    values = {}
    for _, row in data.iloc[pos+1:].iterrows():
        q, val = quarter(row.iloc[0]), row.iloc[col]
        if q is None or pd.isna(val) or str(val).strip() in {"", ".", "#N/A"}:
            continue
        assert q not in values, (q, path)
        val = float(val)
        assert math.isfinite(val)
        values[q] = val / 4
    assert len(values) > 200
    return values, name, label, unit, parse_date(produced.group(1)).date()


def write(path, records):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=records[0])
        writer.writeheader()
        writer.writerows(records)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("raw_dir", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    raw, OUTPUT = args.raw_dir, args.out_dir
    OUTPUT.mkdir(parents=True, exist_ok=True)
    source = list(csv.DictReader(MANIFEST.open()))
    all_levels, audit = [], []
    seen_dates = set()
    # The 2008 Readme gives da as a growth-accounting identity in the same
    # units as dLP. Match legacy labor-productivity values to the next archive,
    # which explicitly declares 400 times the quarterly log change.
    old = pd.read_excel(raw/"data_quarterly_2008.06.24.xls", sheet_name="Data")
    newer = pd.read_excel(raw/"data_quarterly_2009.03.09.xlsx", sheet_name="quarterly", skiprows=1)
    left = {quarter(r.date): r.dlprod for r in old.itertuples()}
    right = {quarter(r.date): r.dLP for r in newer.itertuples()}
    for q in [(1947,3),(1947,4),(1948,1),(1948,2)]:
        assert abs(left[q]-right[q]) < 1e-10
    tax_off = {}
    for item in source:
        name, vintage = item["filename"], date.fromisoformat(item["vintage"])
        path = raw / name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == item["sha256"]
        growth, sheet, label, units, produced = read_sheet(path)
        assert produced <= vintage, name
        last = max(growth)
        # A vintage cannot contain a completed quarter that ends after its date.
        assert (last[0] * 12 + last[1] * 3) <= (vintage.year * 12 + vintage.month), (name, last)
        quarters = sorted(growth)
        assert all((b[0]*4+b[1]) - (a[0]*4+a[1]) == 1 for a,b in zip(quarters,quarters[1:])), name
        if "tax-section-off" in name:
            status = "omit on same date; use later-produced tax-on workbook"
            tax_off = growth
        elif "_exp." in name:
            status = "omit experimental version"
        else:
            status = "include"
        tax_difference = ""
        if "tax-section-on" in name:
            assert tax_off.keys() == growth.keys()
            tax_difference = max(4 * abs(val - tax_off[q]) for q,val in growth.items())
        audit.append(dict(vintage=vintage, production_date=produced, filename=name, sheet=sheet, variable=label, units=units,
                          first_growth=f"{quarters[0][0]}Q{quarters[0][1]}", last_quarter=f"{last[0]}Q{last[1]}",
                          growth_observations=len(quarters), status=status,
                          tax_variant_max_annualized_difference=tax_difference))
        if status != "include":
            continue
        assert vintage not in seen_dates
        seen_dates.add(vintage)
        running, levels = 0.0, {}
        for q in quarters:
            running += growth[q]
            levels[q] = running
        for (year, q), val in levels.items():
            all_levels.append(dict(vintage=vintage.isoformat(), quarter=f"{year}Q{q}", log_level=val-levels[BASE]))
    write(OUTPUT / "g1_tfp_vintages.csv", all_levels)
    write(OUTPUT / "g1_tfp_archive_coverage.csv", audit)
    # Quarters whose initial print could be present in the archive. A later
    # workbook with historical values alone cannot verify what that print was.
    endpoints = {r["last_quarter"] for r in audit if r["status"] == "include"}
    skipped = [str(q) for q in pd.period_range("2007Q2","2023Q4",freq="Q") if str(q) not in endpoints]
    print("Quarters without a workbook ending in that quarter:", ", ".join(skipped))
    print(f"{len(source)} workbooks, {len(seen_dates)} dated vintages, {len(all_levels)} levels.")


if __name__ == "__main__":
    main()
