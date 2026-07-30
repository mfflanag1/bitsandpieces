#!/usr/bin/env python3
"""Check the re-issued audits/ hash chain of this cleaned copy.

  python3 verify_chain_reissue.py                      # the copy on its own
  python3 verify_chain_reissue.py --original TAG_TREE  # also against v1.0.1

TAG_TREE is an unmodified v1.0.1 tree, e.g. from
`git archive v1.0.1 | tar -x -C TAG_TREE`. Nothing is written anywhere.
Exit code 0 means every check passed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDITS = ROOT / "audits"
# The only path edit: the author's home-directory workspace prefix.
PREFIX = re.compile(rb"/Users/[^/]+/projects/economics-research/game-theory/")
WORKSPACE = b"<workspace>/"
# JSON fields that record the SHA-256 of another file in audits/.
JSON_LINKS = [
    ("favorite-211.deletion-witnesses.json", ["checkpoint_sha256"], "favorite-211.shrunk.json"),
    ("favorite-211.structure.json", ["checkpoint_sha256"], "favorite-211.shrunk.json"),
    ("favorite-211.hall-patterns.json", ["checkpoint_sha256"], "favorite-211.shrunk.json"),
    ("favorite-211.hall-patterns.json", ["witnesses_sha256"], "favorite-211.deletion-witnesses.json"),
    ("EIGHT_CELL_CPC_CERTIFICATES.json", ["semantic_binding_sha256"], "semantic-binding.json"),
    ("EIGHT_CELL_CPC_CERTIFICATES.json", ["published_input_audit_sha256"], "PUBLISHED_INPUT_AUDIT.json"),
    ("EFX48_END_TO_END_CERTIFICATE.json", ["direct_allocation_crosscheck", "summary_sha256"], "DIRECT_ALLOCATION_CROSSCHECK.json"),
    ("EFX48_END_TO_END_CERTIFICATE.json", ["published_inputs", "audit_sha256"], "PUBLISHED_INPUT_AUDIT.json"),
    ("EFX48_END_TO_END_CERTIFICATE.json", ["terminal_certificates", "summary_sha256"], "EIGHT_CELL_CPC_CERTIFICATES.json"),
    ("EFX48_CLEAN_SOURCE_REPLAY.json", ["end_to_end_manifest", "manifest_sha256"], "EFX48_END_TO_END_MANIFEST.sha256"),
]
MANIFESTS = ["EIGHT_CELL_CPC_MANIFEST.sha256", "EFX48_END_TO_END_MANIFEST.sha256"]
IDENTICAL_DIRS = ["scripts", "formal"]  # release/RELEASE_NOTES.md: two wording changes (CHAIN_REISSUE.md)

failures: list[str] = []


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok: bool, message: str) -> None:
    print(("ok    " if ok else "FAIL  ") + message)
    if not ok:
        failures.append(message)


def table() -> dict[str, tuple[str, str]]:
    rows = re.findall(
        r"^\| `audits/([^`]+)` \| `([0-9a-f]{64})` \| `([0-9a-f]{64})` \|",
        (ROOT / "CHAIN_REISSUE.md").read_text(),
        flags=re.M,
    )
    return {name: (original, cleaned) for name, original, cleaned in rows}


def check_copy(rows: dict[str, tuple[str, str]]) -> None:
    files = sorted(p.name for p in AUDITS.iterdir() if p.is_file())
    check(sorted(rows) == files, f"CHAIN_REISSUE.md table lists all {len(files)} audits/ files")
    for name in files:
        if name in rows:
            check(sha256(AUDITS / name) == rows[name][1], f"audits/{name} has its cleaned SHA-256")
    for citing, keys, target in JSON_LINKS:
        value = json.loads((AUDITS / citing).read_text())
        for key in keys:
            value = value[key]
        check(value == sha256(AUDITS / target), f"{citing} {'.'.join(keys)} = SHA-256 of {target}")
    for manifest in MANIFESTS:
        in_copy = 0
        for line in (AUDITS / manifest).read_text().splitlines():
            digest, relative = line.split("  ", 1)
            local = AUDITS / Path(relative).name
            if local.is_file():
                in_copy += 1
                check(digest == sha256(local), f"{manifest}: {relative}")
        print(f"      {manifest}: {in_copy} entries checked here; the rest name bundle-only files")
    stale = [
        (name, original)
        for name, (original, cleaned) in rows.items()
        if original != cleaned
        for path in AUDITS.iterdir()
        if original in path.read_text()
    ]
    check(not stale, "no audits/ file still cites a superseded v1.0.1 hash")


def check_original(tag: Path, rows: dict[str, tuple[str, str]]) -> None:
    renames = [(o.encode(), c.encode()) for o, c in rows.values() if o != c]
    for name, (original, cleaned) in sorted(rows.items()):
        source = tag / "audits" / name
        check(sha256(source) == original, f"v1.0.1 audits/{name} has its original SHA-256")
        rebuilt = PREFIX.sub(WORKSPACE, source.read_bytes())
        for old, new in renames:
            rebuilt = rebuilt.replace(old, new)
        check(rebuilt == (AUDITS / name).read_bytes(),
              f"audits/{name} = v1.0.1 file with only the path and hash substitutions")
    for directory in IDENTICAL_DIRS:
        sources = [
            p for p in sorted((tag / directory).rglob("*"))
            if p.is_file() and not {"__pycache__", ".lake"} & set(p.parts)
        ]
        same = all(
            (ROOT / p.relative_to(tag)).is_file()
            and (ROOT / p.relative_to(tag)).read_bytes() == p.read_bytes()
            for p in sources
        )
        check(same, f"{directory}/: all {len(sources)} v1.0.1 files byte-identical in the copy")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", type=Path, help="an unmodified v1.0.1 tree")
    args = parser.parse_args()
    rows = table()
    check_copy(rows)
    if args.original:
        check_original(args.original.resolve(), rows)
    print("ALL CHECKS PASSED" if not failures else f"{len(failures)} CHECK(S) FAILED")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
