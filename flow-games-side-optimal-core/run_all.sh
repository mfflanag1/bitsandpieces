#!/bin/sh
# Re-run every checker in this folder; JSON reports go to outputs/.
# Python 3.10+, standard library only. Optional: z3 for the --smt queries;
# NumPy/SciPy only for the discovery script (not run here).
set -e
PY=${PYTHON:-python3}
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$ROOT/outputs"
V="$ROOT/verifiers"

# Theorem 3.1 (twelve-owner example)
$PY -I -B -O "$V/endpoint/verify_endpoint.py"             > "$OUT/endpoint_verify.json"
$PY -I -B -O "$V/endpoint/check_endpoint_certificates.py" > "$OUT/endpoint_certificates_check.json"
# Theorem 4.1 / Prop 4.2 (unit chains) and capacity calibrations; Section 7 (K = 4 identities)
$PY -I -B -O "$V/short_flow/verify_initial.py"            > "$OUT/short_flow_initial.json"
$PY -I -B -O "$V/short_flow/verify_certificates.py"       > "$OUT/short_flow_certificates.json"
$PY -I -B -O "$V/short_flow/verify_four_sector.py"        > "$OUT/four_sector_identities.json"
# Historical eight-case flow calibration (does NOT check Theorem 3.1)
$PY -I -B -O "$V/flow_calibration/verify.py"              > "$OUT/flow_calibration.json"
# Section 8 (these import sibling modules, so no -I)
SMT=""
if $PY -c "import z3" 2>/dev/null; then SMT="--smt"; fi
cd "$V/ancillary"
$PY -B -O verify_sector_min_core.py               > "$OUT/anc_sector_min_core.json"
$PY -B -O verify_coattainability.py $SMT          > "$OUT/anc_coattainability.json"
$PY -B -O verify_broken_ring.py                   > "$OUT/anc_broken_ring.json"
$PY -B -O ring_zero.py $SMT                       > "$OUT/anc_ring_zero.json"
$PY -B -O verify_cyclic_necessity.py              > "$OUT/anc_cyclic_necessity.json"
echo "all checkers passed"
