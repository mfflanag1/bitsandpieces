#!/usr/bin/env python3
"""Verify locally acquired inputs against the corrected private packet manifest."""

from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def canonical_csv_sha256(path: Path) -> tuple[int, int, str]:
    """Hash the CSV header then sorted data rows; preserve field strings."""
    with path.open(newline="", encoding="utf-8-sig") as stream:
        rows = list(csv.reader(stream))
    digest = hashlib.sha256()
    for row in [rows[0], *sorted(rows[1:])]:
        digest.update(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode())
        digest.update(b"\n")
    return len(rows) - 1, len(rows[0]), digest.hexdigest()


def main() -> None:
    manifest = json.loads((ROOT / "INPUT_MANIFEST.json").read_text())
    for record in manifest["raw_inputs"]:
        path = ROOT / record["bundle_alias"]
        if not path.is_file():
            raise FileNotFoundError(f"Missing {record['name']}: {path}")
        exact = sha256(path) == record["sha256"]
        if not exact and "order_insensitive_sha256" in record:
            count, columns, canonical = canonical_csv_sha256(path)
            if (count, columns, canonical) != (33047, 34, record["order_insensitive_sha256"]):
                raise ValueError(f"OECD content mismatch: {path}")
            print(f"{record['name']}: equivalent rows, reordered")
        elif not exact:
            raise ValueError(f"Hash mismatch for {record['name']}: {path}")
        else:
            print(f"{record['name']}: exact hash")
    print("All eight raw inputs verified")


if __name__ == "__main__":
    main()
