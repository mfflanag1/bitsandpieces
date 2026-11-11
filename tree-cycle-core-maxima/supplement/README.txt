Supplementary material
Protecting individual core maxima in multi-sided assignment markets: cycles, trees and subsidies

Python programs that recompute finite statements of the paper for small parameters.
They corroborate the proofs in the listed cases; no statement of the paper depends on them.

Part A (Sections 3 and 4: cyclic markets, triangle simplex, tree clipping)
  cd part_A_graphs_trees
  bash build.sh          # standard-library exact rational checks
  bash build.sh --smt    # additionally runs Z3 queries (tested with Python 3.10.14, z3-solver 5.0.0.0)
  Reports are written to verification/*/VERIFICATION.json, CLIPPING_RESULTS.json and verification/results/.

Part B (Section 6: subsidy identities and the family M^l, l <= 12)
  cd part_B_subsidy
  python3 -B -O verification/verify.py --output fresh-check.json
  Standard library only. validation/FRESH_SHARP_CHECKS.json is an earlier recorded run.

Both parts were last run on 9 November 2026 (Python 3.10.14, z3 5.0.0); both returned PASS.

Expected output and runtime (9 November 2026, macOS arm64, Python 3.10.14, z3 5.0.0)
  Part A, bash build.sh --smt: about 21 s; verification/results/SUMMARY.json has
    "status": "PASS" for the stages tree_extension, graph_dichotomy and
    simultaneous_protection. The log of this run is output/part_A_build_smt.log.
  Part B, verify.py: about 1 s; prints a JSON summary with "status": "PASS" and writes
    fresh-check.json. The log of this run is output/part_B_verify.log.

Licence: MIT (see LICENSE). SHA256SUMS lists the SHA-256 hash of every file
(check with: shasum -a 256 -c SHA256SUMS).

What each program checks (Section 8 of the paper)
  part_A_graphs_trees/verification/graph_dichotomy/verify.py
      Thirteen pairs (G, q) with up to eight sectors: builds M_{G,q}, checks that the two
      allocations of Section 3 cover every team, the shortfall, the unmatched set and the
      pinned payoffs, plus negative checks; with --smt, Z3 queries on the same cores.
  part_A_graphs_trees/verification/simultaneous_protection/verify.py
      The triangle with q <= 8: the vertices of the simplex, the maxima (7) and the
      allocation of Proposition 3.4, and their embeddings into larger cycles; with --smt,
      Z3 confirms for q <= 4 that the simplex description (Proposition 3.3) agrees with the
      team inequalities.
  part_A_graphs_trees/verification/tree_extension/check_clipping.py  (with --smt)
      Fifteen random tree markets: Lemma 4.3 applied 120 times, compared with the team
      inequalities.
  part_B_subsidy/verification/verify.py
      Runs verify_sharp_aggregation.py and tree_certificate.py: the identities behind
      Lemma 6.5 and Remark 6.7 symbolically, Proposition 6.9 for l <= 12, and rejection of
      deliberately corrupted inputs. Input files are checked against PROVENANCE.json.
