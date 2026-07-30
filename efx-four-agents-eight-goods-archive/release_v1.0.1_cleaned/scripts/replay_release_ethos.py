#!/usr/bin/env python3
"""Replay all eight relocated CPC proofs with Ethos."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import time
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

EXPECTED_INCLUDES = (
    '(include "../signatures/cpc/Cpc.eo")',
    '(include "../signatures/cpc/expert/CpcExpert.eo")',
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--ethos", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    root = args.root.resolve()
    ethos = args.ethos.resolve()
    records = []
    started = time.monotonic()
    for cell in CELLS:
        proof = root / "proofs" / f"{cell}.independent.cpc"
        with proof.open() as handle:
            includes = tuple(handle.readline().rstrip("\n") for _ in range(2))
        if includes != EXPECTED_INCLUDES:
            raise RuntimeError(f"{cell}: CPC includes are not relocatable")
        cell_started = time.monotonic()
        completed = subprocess.run(
            [str(ethos), str(proof)],
            cwd=root,
            text=True,
            capture_output=True,
            check=False,
        )
        elapsed = time.monotonic() - cell_started
        verdict = completed.stdout.strip()
        if completed.returncode != 0 or verdict != "correct":
            raise RuntimeError(
                f"{cell}: Ethos failed with code {completed.returncode}, "
                f"stdout={verdict!r}, stderr={completed.stderr[-500:]!r}"
            )
        records.append(
            {
                "cell": cell,
                "proof": str(proof.relative_to(root)),
                "proof_sha256": sha256(proof),
                "proof_bytes": proof.stat().st_size,
                "elapsed_seconds": elapsed,
                "returncode": completed.returncode,
                "verdict": verdict,
            }
        )
        print(f"{cell}: correct ({elapsed:.3f}s)", flush=True)

    report = {
        "schema": "efx48-relocated-ethos-replay-v1",
        "scope": "all eight CPC proofs after replacement of host-absolute includes",
        "ethos": str(ethos),
        "ethos_sha256": sha256(ethos),
        "cell_count": len(records),
        "correct_count": len(records),
        "all_correct": True,
        "elapsed_seconds": time.monotonic() - started,
        "records": records,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
