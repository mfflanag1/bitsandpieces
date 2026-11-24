"""Fetch John Fernald's archived quarterly TFP workbooks and check their SHA-256.

The workbooks are not redistributed here: the archive (linked from
https://www.johnfernald.net/TFP) carries no licence.  manifest.csv lists, for each
of the 98 workbooks dated 2007-08-16 to 2025-03-07, the public view link, the
direct-download link, the byte count and the SHA-256 recorded when the files were
retrieved on 18 Nov 2026.  The parser uses 96 of them (one experimental file and
one same-day tax-off duplicate are excluded; see parse.py).

    python -I -B fetch.py RAW_DIR

Files already present in RAW_DIR are only re-hashed.  A hash mismatch is an
error: the author may have replaced a file, and the results here then no longer
apply to it.
"""

import argparse
import csv
import hashlib
import subprocess
import sys
from pathlib import Path

MANIFEST = Path(__file__).resolve().parent / "manifest.csv"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("raw_dir", type=Path)
    raw = parser.parse_args().raw_dir
    raw.mkdir(parents=True, exist_ok=True)
    bad = []
    rows = list(csv.DictReader(MANIFEST.open()))
    for row in rows:
        target = raw / row["filename"]
        if not target.exists():
            part = target.with_suffix(target.suffix + ".part")
            subprocess.run(
                ["curl", "--silent", "--show-error", "--fail", "--location",
                 "--max-time", "65", "--retry", "2", "--output", str(part), row["download"]],
                check=True,
            )
            part.replace(target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        if digest != row["sha256"]:
            bad.append(row["filename"])
    print(f"{len(rows) - len(bad)} of {len(rows)} workbooks match manifest.csv")
    if bad:
        print("MISMATCH:", *bad, sep="\n  ")
        sys.exit(1)


if __name__ == "__main__":
    main()
