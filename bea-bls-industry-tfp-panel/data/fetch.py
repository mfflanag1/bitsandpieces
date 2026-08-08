"""Fetch the BEA-BLS integrated production account workbooks used by build_panel.py.

    python -I -B fetch.py RAW_DIR

The URLs are those linked from
https://www.bea.gov/data/special-topics/integrated-industry-level-production-account-klems
(checked 26 Nov 2026; byte counts matched the files used here).  BEA may
replace a file with a revised release at the same or a new URL; a hash mismatch
means the panel built from it is a different vintage from the one shipped here.
The contributions workbook in the source repository is not needed for the panel.
"""

import argparse
import hashlib
import subprocess
from pathlib import Path

FILES = {
    "production_1997_2024.xlsx": (
        "https://www.bea.gov/sites/default/files/2026-04/"
        "BEA-BLS-industry-level-production-account-1997-2024.xlsx",
        "00ec79ec205d7f72c26e692798fd972e4e631734dc1ec4fa8617f2c95632a86a",
    ),
    "underlying_1947_2016.xlsx": (
        "https://www.bea.gov/sites/default/files/2020-11/"
        "KLEMS-Research-Tables-Underlying-Data_0.xlsx",
        "2adcff255671f4f2d62a05d272389f1d9186b797a0dea5451a9fca25d6366603",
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
                 "--user-agent", "Mozilla/5.0", "--max-time", "120",
                 "--output", str(target), url],
                check=True,
            )
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        print(f"{name}: {'matches' if digest == expected else 'DIFFERS (got ' + digest + ')'}")


if __name__ == "__main__":
    main()
