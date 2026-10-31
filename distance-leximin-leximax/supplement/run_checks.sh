#!/bin/sh
# Run every program of this package; logs go to output/.
# Needs Python 3 with z3-solver, the z3 executable, and for the six-player replay
# cvc5 1.3.3 and Ethos 0.2.3 (set CVC5, ETHOS and CPC_SIGNATURES; see README.md);
# the same tools are needed for the five-player proofs.
cd "$(dirname "$0")" || exit 1
mkdir -p output output/regenerated_formulas
status=0
step() { name=$1; shift
  echo "### $name $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  /usr/bin/time -p "$@" > "output/$name.log" 2>&1; rc=$?
  echo "exit $rc"; [ $rc -eq 0 ] || status=1; }
step p2_selectors_suite   python3 constructions/selectors/verification/run_checks.py
step p3_assignment_suite  python3 constructions/assignment/verification/run_checks.py
step lower_bound_games    python3 verifiers/lower_bound_games.py
step moderate_selectors   python3 constructions/moderate/exact_selectors.py
step moderate_proof_steps python3 constructions/moderate/proof_steps.py
step g23_witness          python3 verifiers/s6/verify_g23_witness.py
step controls             python3 verifiers/controls.py
# Appendix A.2: 2961 five-player systems in six shards (about 4 minutes on 6 cores).
for k in 0 1 2 3 4 5; do
  python3 verifiers/s5close/batch3.py 1/2 6 $k --no-anchors > output/s5_shard_$k.log 2>&1 &
done
wait
step s5_compare           python3 verifiers/s5close/compare_with_archive.py
# Appendix A.2/A.3: cvc5 proofs of the 2961 systems, each checked by Ethos against its formula
# (about 25 minutes on 8 cores; proofs are hashed and deleted, a sample is kept).
step s5_cpc               python3 verifiers/s5close/prove_s5_cpc.py --jobs 8
step s5_cpc_controls      python3 verifiers/s5close/prove_s5_cpc_controls.py
# Appendix A.1: regenerate the fifteen formulas and compare them byte for byte.
regen() { python3 verifiers/s6/export_strict_exchange_bound_smt.py --case "$1" \
            --output "output/regenerated_formulas/strict_exchange_$1.smt2" &&
          cmp "output/regenerated_formulas/strict_exchange_$1.smt2" \
              "verifiers/s6/certificates/strict_exchange_$1.smt2" && echo "$1 identical"; }
for p in 1 2 3 4 5; do for m in 1 2 3 4 5; do t=$((6-p-m)); [ $t -ge 0 ] && echo p${p}_n${m}_t${t}; done; done > output/s6_cases.txt
( while read c; do regen "$c" & done < output/s6_cases.txt; wait ) > output/s6_regenerate.log 2>&1
[ "$(grep -c identical output/s6_regenerate.log)" = 15 ] || status=1
echo "s6 regenerated identical: $(grep -c identical output/s6_regenerate.log)/15"
step s6_replay            python3 verifiers/s6/replay_frozen_formulas.py
echo "overall: $([ $status -eq 0 ] && echo PASS || echo FAIL)"
exit $status
