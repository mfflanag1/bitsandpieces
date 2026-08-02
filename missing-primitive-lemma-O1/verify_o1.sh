#!/bin/sh
# Replays every computation used by the proof of Lemma O1 for n <= 6.
# Needs Python >= 3.10 and numpy (the independent check needs only the
# standard library). Several scripts rewrite their own output files in
# results/; the checksum step then confirms that the outputs are unchanged.
set -e
PY=${PY:-python3}
cd "$(dirname "$0")/code"
echo "== DT/BDD verification implementations (worldB anchors) =="
$PY verify_worldB.py
echo "== n=4 base facts F1-F4 (Theorem D) =="
$PY kernel5_base.py
echo "== two-defect table, all orders (Theorem E, case B*=10) =="
$PY two_defect.py
echo "== m=5 caps by shape-free pair enumeration (Theorem E, cases B*=6..9) =="
$PY verify_buckets.py
echo "== discovery-grade cap enumerations (frontier5, cap5_exact) =="
$PY frontier5.py
$PY cap5_exact.py
echo "== checksums of stored outputs =="
(cd ../results && shasum -a 256 -c SHA256SUMS)
echo "== independent re-implementation (standard library only) =="
$PY ../checks/independent_check.py
echo "ALL O1 VERIFICATIONS COMPLETE"
