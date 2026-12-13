#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build
for m in Graph Gadgets Equality Weighted Guard GuardTransport Girth Switch Copies LastZero PinCycle PinTransport CycleOps PinGirth Wiring CoreEq BaseEquiv Tracks Runs TrackGirth BaseTransfer BaseGirth CofiniteCompose; do
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$m"
done
