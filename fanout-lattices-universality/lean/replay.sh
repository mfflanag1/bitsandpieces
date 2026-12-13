#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build
for m in LatticeCore Rules Chain Structural Normalization; do
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$m"
done
