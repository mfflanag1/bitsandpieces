#!/bin/sh
# Download METR's two public run files (not redistributed here: the METR repository has no
# licence file) and check their SHA-256 against the values the analysis expects.
# Usage: sh fetch_metr_runs.sh [target_dir]   (default: ./metr_raw)
# Then: export TH11=<target_dir>/th11_runs.jsonl TH10=<target_dir>/th10_runs.jsonl
set -eu

DIR="${1:-metr_raw}"
BASE="https://raw.githubusercontent.com/METR/eval-analysis-public/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports"
mkdir -p "$DIR"

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
    else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

fetch() {  # name url expected_sha256
    curl -fsSL -o "$DIR/$1" "$2"
    got=$(sha256 "$DIR/$1")
    if [ "$got" = "$3" ]; then echo "OK   $1"; else echo "FAIL $1: got $got, expected $3" >&2; exit 1; fi
}

fetch th11_runs.jsonl "$BASE/time-horizon-1-1/data/raw/runs.jsonl" \
    609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd
fetch th10_runs.jsonl "$BASE/time-horizon-1-0/data/raw/runs.jsonl" \
    f489d11728909937dad99ba1ed2d7c40efe12a766891e67dbc7c2486a3311236
