#!/usr/bin/env python3
"""Create or verify the deterministic SHA-256 manifest for a release tree."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path


MANIFEST = "MANIFEST.sha256"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def members(root: Path) -> list[Path]:
    return sorted(
        path
        for path in root.rglob("*")
        if path.is_file() and path.relative_to(root).as_posix() != MANIFEST
    )


def create(root: Path) -> None:
    paths = members(root)
    lines = [
        f"{sha256(path)}  {path.relative_to(root).as_posix()}"
        for path in paths
    ]
    (root / MANIFEST).write_text("\n".join(lines) + "\n")
    print(f"wrote {MANIFEST}: {len(paths)} entries")


def verify(root: Path) -> None:
    manifest = root / MANIFEST
    expected = {}
    for line_number, line in enumerate(manifest.read_text().splitlines(), 1):
        try:
            digest, relative = line.split("  ", 1)
        except ValueError as error:
            raise RuntimeError(
                f"{MANIFEST}:{line_number}: malformed entry"
            ) from error
        expected[relative] = digest
    actual_paths = {
        path.relative_to(root).as_posix(): path for path in members(root)
    }
    if set(expected) != set(actual_paths):
        missing = sorted(set(expected) - set(actual_paths))
        extra = sorted(set(actual_paths) - set(expected))
        raise RuntimeError(f"manifest members differ: missing={missing}, extra={extra}")
    mismatches = [
        relative
        for relative, path in actual_paths.items()
        if sha256(path) != expected[relative]
    ]
    if mismatches:
        raise RuntimeError(f"hash mismatches: {mismatches}")
    print(f"verified {MANIFEST}: {len(expected)} entries")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument(
        "--verify",
        action="store_true",
        help="verify an existing manifest instead of replacing it",
    )
    args = parser.parse_args()
    root = args.root.resolve()
    if args.verify:
        verify(root)
    else:
        create(root)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
