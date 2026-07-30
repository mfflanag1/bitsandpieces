#!/usr/bin/env python3
"""Verify that CPC relocation changes only the two include commands."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


CELLS = (
    "favorite-211",
    "favorite-31",
    "favorite-22",
    "top4-second1111",
    "top4-second4",
    "top4-second31",
    "top4-second22",
    "top4-second211",
)

RELOCATED_INCLUDES = (
    b'(include "../signatures/cpc/Cpc.eo")\n',
    b'(include "../signatures/cpc/expert/CpcExpert.eo")\n',
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def body_sha256(path: Path) -> tuple[tuple[bytes, bytes], str]:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        includes = (handle.readline(), handle.readline())
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return includes, digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("original_root", type=Path)
    parser.add_argument("relocated_root", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    original_root = args.original_root.resolve()
    relocated_root = args.relocated_root.resolve()
    records = []
    for cell in CELLS:
        filename = f"{cell}.independent.cpc"
        original = original_root / "proofs" / filename
        relocated = relocated_root / "proofs" / filename
        original_includes, original_body = body_sha256(original)
        relocated_includes, relocated_body = body_sha256(relocated)
        if original_body != relocated_body:
            raise RuntimeError(f"{cell}: proof body changed during relocation")
        if relocated_includes != RELOCATED_INCLUDES:
            raise RuntimeError(f"{cell}: unexpected relocated includes")
        if not all(b"/" in line and b"Cpc" in line for line in original_includes):
            raise RuntimeError(f"{cell}: unexpected original includes")
        records.append(
            {
                "cell": cell,
                "original_proof_sha256": sha256(original),
                "relocated_proof_sha256": sha256(relocated),
                "proof_body_sha256": original_body,
                "body_byte_identical": True,
                "changed_line_count": 2,
            }
        )
        print(f"{cell}: body identical", flush=True)

    report = {
        "schema": "efx48-cpc-relocation-audit-v1",
        "method": (
            "SHA-256 of every byte after the first two lines, with exact "
            "validation of the two replacement include commands"
        ),
        "cell_count": len(records),
        "all_bodies_identical": True,
        "changed_line_count_per_proof": 2,
        "records": records,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
