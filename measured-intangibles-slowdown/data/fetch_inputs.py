#!/usr/bin/env python3
"""Download the five locked inputs from their owners and check SHA-256.

    python3 data/fetch_inputs.py raw            # BEA files only (public domain)
    python3 data/fetch_inputs.py raw --euklems  # also the two EUKLEMS files

The April 2025 BEA article is a live web page whose bytes have changed since
the lock, so the exact locked snapshot shipped in data/bea_snapshot/ is copied
instead. The EUKLEMS files are downloaded from the owner's links for your own
use; their redistribution terms are unverified, so this repository does not
include them or any table derived from them.
"""

from __future__ import annotations

import argparse
import hashlib
import shutil
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
BEA = "https://www.bea.gov/sites/default/files/2026-04/"
SOURCES = {
    "bea_ilpa_2026/production_account_1997_2024.xlsx": (
        BEA + "BEA-BLS-industry-level-production-account-1997-2024.xlsx",
        464519, "00ec79ec205d7f72c26e692798fd972e4e631734dc1ec4fa8617f2c95632a86a"),
    "bea_ilpa_2026/contributions_1998_2024.xlsx": (
        BEA + "BEA-BLS-industry-level-production-account-1998-2024-CONTR.xlsx",
        378319, "1e8b988c9109a1cf6ca6d161f591c3eb4e1bcb72f0faac109db14e6b4c039408"),
    "bea_ilpa_2025/scb_1997_2023.html": (
        "snapshot", 106567, "d6389564d9414978740fde7ee29bd2b9bc5840a06cf614c638ed40a78407461e"),
}
EUKLEMS = {
    "euklems_intanprod/us_growth_accounts.xlsx": (
        "https://www.dropbox.com/s/sbqj0ilaciajgw2/US_growth%20accounts.xlsx?dl=1",
        954894, "d427ae528e89e7e08a3c31f30beb10e2d0de02999cb3d0dd5212a330413c6ca1"),
    "euklems_intanprod/all_countries_growth_accounts_2025.csv": (
        "https://www.dropbox.com/s/w0mdttie9kjlh82/growth%20accounts.csv?dl=1",
        297155125, "16cdaf12aa2c38ea730951e3f102f093ccfe2eb64f9f5ee9bb9c58963686c6f1"),
}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw_dir", type=Path)
    parser.add_argument("--euklems", action="store_true")
    args = parser.parse_args()
    sources = dict(SOURCES, **(EUKLEMS if args.euklems else {}))
    failures = 0
    for name, (url, size, expected) in sources.items():
        target = args.raw_dir / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file():
            if url == "snapshot":
                shutil.copyfile(HERE / "bea_snapshot" / name, target)
            else:
                request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(request, timeout=600) as response, target.open("wb") as out:
                    shutil.copyfileobj(response, out)
        ok = target.stat().st_size == size and sha256(target) == expected
        failures += not ok
        print(f"{'ok      ' if ok else 'MISMATCH'} {name}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
