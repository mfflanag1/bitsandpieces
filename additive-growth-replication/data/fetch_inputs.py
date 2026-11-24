"""Fetch the two non-Fernald inputs and check them against the hashes used here.

Neither file is redistributed in this folder:
- BCL (Bergeaud, Cette and Lecat long-term productivity database, v2.6): the
  site carries a copyright notice and no licence.
- Philadelphia Fed Real-Time Data Set, output per hour, quarterly vintages
  (OPHQvQd.xlsx): the page says "All rights reserved".

    python -I -B fetch_inputs.py RAW_DIR

The OPH file is updated every quarter, so a fresh download will not match the
hash below.  The scripts here use only vintages 1998Q4 to 2026Q2; earlier
columns of the live file are expected to be unchanged, but a mismatch means that
has to be checked rather than assumed.  The analysis copy was downloaded on
6 Aug 2026; its last vintage is 2026Q2.
"""

import argparse
import hashlib
import subprocess
from pathlib import Path

FILES = {
    "bcl_database.xlsx": (
        "https://www.longtermproductivity.com/download/BCLDatabase_online_v2.6.xlsx",
        "e35e1b91ab4f799b6a10b45050af820237d6f859ea712dc879f276e434024a98",
    ),
    "oph_quarterly_vintages.xlsx": (
        "https://www.philadelphiafed.org/-/media/FRBP/Assets/Surveys-And-Data/"
        "real-time-data/data-files/xlsx/OPHQvQd.xlsx",
        "218e5a72177a1e05e7c12a1a07ad8ae9710d7f347c219b9bbd438e6ccb40942e",
    ),
}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("raw_dir", type=Path)
    raw = parser.parse_args().raw_dir
    raw.mkdir(parents=True, exist_ok=True)
    for name, (url, expected) in FILES.items():
        target = raw / name
        if not target.exists():
            subprocess.run(
                ["curl", "--silent", "--show-error", "--fail", "--location",
                 "--max-time", "120", "--output", str(target), url],
                check=True,
            )
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        status = "matches" if digest == expected else f"DIFFERS (got {digest})"
        print(f"{name}: {status}")


if __name__ == "__main__":
    main()
