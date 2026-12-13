# Lemma O1: parity uniquely maximizes DTsize / BDD\*

**Status: PROVED for every n ≥ 3.** The [all-dimensions proof](O1-all-dimensions.md) is analytic and uses ordinary reduced OBDDs without complemented edges. It was independently reviewed by a second AI worker, but has not been human-refereed or fully formalized. The [Lean checkpoint](lean/) verifies the strict small-budget case for n ≥ 4 essential variables. The original computer-assisted result for 3 ≤ n ≤ 6 and its checks are preserved below.

Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

## The result

For f : {0,1}^n → {0,1}:

- DTsize(f) is the size of a smallest decision tree, counting internal nodes;
- BDD\*(f) is the smallest reduced-OBDD size over all variable orders, counting non-terminal nodes.

For every n ≥ 3, the ratio DTsize/BDD\* is maximized exactly by ⊕_n and ¬⊕_n, where it equals (2^n − 1)/(2n − 1).

**Correction to the original statement.** The source program stated O1 "for every n", but at n = 2 uniqueness fails: all 14 non-constant functions tie at ratio 1. The right range is n = 1 and n ≥ 3.

`O1-all-dimensions.md` gives the current proof. `note.md` is the historical November note, including the then-open status and the finite proof. Run `python3 -I -B checks/check_o1_all_dimensions.py` to replay the sanity checks for the new proof.

## What was checked, and how (26 Nov 2026)

1. **Original verifiers, replayed on a copy.** `verify_o1.sh` runs:
   - the DT/OBDD verification implementations;
   - the n = 4 base facts F1–F4;
   - the m = 5 two-defect table over all orders;
   - the shape-free cap enumeration and the discovery cap scripts;
   - the SHA-256 checksums of the stored outputs.

   All passed, in about 6 minutes. The regenerated output files are byte-identical to the stored ones. The log is `checks/verify_o1_rerun.log`. The source program's full `./verify.sh` at tag v1.0 was also replayed on a clean `git archive` copy and passed in about 10 minutes, with every checksum OK.
2. **Independent re-implementation.** `checks/independent_check.py` uses the standard library only and shares no code with the original. It re-derives each of the following from scratch:
   - exhaustive O1 at n ≤ 4, including the n = 2 tie;
   - F1–F4;
   - the two-defect and one-defect values at m = 5;
   - parity's 9 nodes in all 120 orders;
   - the exact caps cap₅(5..8) = 8, 13, 15, 23.

   It runs in about 40 seconds, and every check passed (`checks/independent_check.log`).
3. **Model read of the hand cascade.** Claude read Theorems C, D and E (case analysis, thresholds, strictness) against the computed inputs on 26 Nov 2026. This is a model review, not a referee report, and it found no gap. Two points it surfaced:
   - **The n = 2 exception** above.
   - **The B\* = 10 case of Theorem E relies on the edge-isoperimetric inequality of the 5-cube.** That inequality is a standard theorem (Harper, Bernstein, Hart) but is not computed here.

## Reproduce

```
PY=python3 ./verify_o1.sh                         # about 6 min; needs numpy
python3 -I -B checks/independent_check.py         # about 40 s; standard library only
```

## Contents

- `note.md`: the short note.
- `code/`: the O1-relevant scripts from the source program, unchanged.
  - `worldB.py`, `verify_worldB.py`: DT and OBDD implementations.
  - `kernel5_base.py`: facts F1–F4.
  - `two_defect.py`: the two-defect table.
  - `verify_buckets.py`, `frontier5.py`, `cap5_exact.py`, `classify23.py`: the m = 5 caps and the classification.
  - `counterexample4.py`, `verify_counterexample4.py`: the n = 4 sweep.
  - `o1_search.py`: the n = 5, 6 near-parity hunts, which are a search and not part of the proof.
- `results/`: the stored outputs from August 2026, with `SHA256SUMS`.
- `checks/`: the independent check and the re-run logs.

## Not included, and why

- **Full Lean formalization.** The [Lean checkpoint](lean/) covers the strict bound for ordinary ordered diagrams with B ≤ 2n − 2 reachable branch nodes and n ≥ 4 essential variables. The n = 3, large-budget, equality, and remaining global cases are not part of this checkpoint.
- **The rest of the "missing-primitive" program.** This covers the barrier taxonomy, the glue primitive's other properties, the largeness-pincer metatheorem schema (a formulation, not a theorem), and the "ignition" computation. None of it is part of O1, so it is not included.
- **Full hand proofs of Lemma A, Proposition B and Theorems C–E.** These are in the source program's `SURVIVING_PRIMITIVE.md` §7.1, which is not copied; `note.md` restates what the theorem uses. A short LaTeX write-up with complete proofs would be the next step if this is to be posted.
- **Prior art.** A human check has not been done of Knuth TAOCP §7.1.4, Wegener's 2000 monograph (chapters 2 and 4) and the full text of Wegener 1984. Automated searches found no statement of the exact maximum.
