#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--lean) ;;
  *) echo "Usage: bash replay.sh [--lean]" >&2; exit 2 ;;
esac
sha256sum -c SHA256SUMS
for dir in eventually-one periodic-tail alternating-defects nonperiodic-and-membership period-three-degree-bounds; do
  (
    cd "$dir"
    for fixture in replay*.cjs; do
      node "$fixture"
    done
  )
done
if [[ "${1:-}" == "--lean" ]]; then
  cd lean-cofinite
  bash replay.sh
fi
