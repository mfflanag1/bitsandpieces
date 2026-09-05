#!/bin/sh
# Run every program of this package; logs and JSON results go to output/.
cd "$(dirname "$0")" || exit 1
mkdir -p output
status=0
step() { name=$1; shift
  echo "### $name $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  /usr/bin/time -p "$@" > "output/$name.log" 2>&1; rc=$?
  echo "exit $rc"; [ $rc -eq 0 ] || status=1; }
step unique_richest_family python3 src/verify_unique_richest_family.py --max-players 12 --exact-lmin-through 7 --output output/unique_richest_family.json
step two_poorer_rich_family python3 src/verify_two_poorer_rich_family.py --max-poorer-block 5 --max-rich-block 10 --exact-replay-m2-h4 --output output/two_poorer_rich_family.json
step three_poorer_boundary_family python3 src/verify_three_poorer_boundary_family.py --max-poorer-side 6 --max-richer-suffix 6 --exact-replay-through-players 6 --output output/three_poorer_boundary_family.json
step families_closed python3 verifiers/part/families_closed.py
step monotonicity_example python3 verifiers/cc/verify_monotonicity_example.py
step check_manuscript_claims python3 independent_check/check_manuscript_claims.py
step check_large_core python3 independent_check/check_large_core.py
echo "overall: $([ $status -eq 0 ] && echo PASS || echo FAIL)"
exit $status
