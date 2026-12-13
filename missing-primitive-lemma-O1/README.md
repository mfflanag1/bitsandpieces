# Parity uniquely maximizes decision-tree size over OBDD size (Lemma O1)

**Maxwell Flanagan · 13 December 2026 · Preprint 1**

[Read the note (PDF)](paper/parity-obdd-ratio.pdf) · [LaTeX source](paper/parity-obdd-ratio.tex) · [Proof as first written](O1-all-dimensions.md) · [Lean files](lean/) · [Earlier finite proof](note.md)

For f : {0,1}^n → {0,1}:

- D(f) is the size of a smallest decision tree, counting internal nodes;
- B(f) is the smallest size of an ordered binary decision diagram for f over all variable orders, counting non-terminal nodes. Edges are ordinary. There are no complemented edges.

**Theorem.** For every n ≥ 3, D(f)/B(f) ≤ (2^n − 1)/(2n − 1), with equality exactly for parity ⊕_n and its complement.

**The cases n ≤ 2.** The bound also holds for n = 1 and n = 2. At n = 1 the only nonconstant functions are parity and its complement. **At n = 2 uniqueness fails:** all 14 nonconstant functions have ratio 1. The original statement of Lemma O1 said "for every n". The correct range for uniqueness is n = 1 and n ≥ 3.

**Status.** AI-assisted and not refereed by a human. The proof for all n ≥ 3 is elementary and uses no enumeration. A Lean 4 development checks the theorem for all n ≥ 3. Whether the result is new has not been established: automated searches found no statement of the exact maximum, and Knuth TAOCP §7.1.4 and Wegener's 2000 monograph have not been checked by a person. No priority is claimed.

## What Lean checks

`O1Unfolding.CanonicalPresentation.lemma_O1_unrestricted` (Lean 4.32.2, pinned Mathlib, standard axioms only, no `sorry`, no `native_decide`) states, for every n ≥ 3 and every Boolean function f on n coordinates, that minimum D and B exist and

    D/B ≤ (2^n − 1)/(2n − 1), with equality iff f is parity or its complement.

The formal model:

- **D** is the least number of branches of a binary decision tree that evaluates to f. Different branches may use different orders and repeated queries are allowed. The read-once minimum is proved equal.
- **B** is the least number of reachable branch keys over all finite ordered presentations of f and all variable permutations. A presentation has canonical terminals, two distinct children at every reachable branch, no two reachable keys with the same label, and query indices that increase along edges in the chosen order. Levels may be skipped. Complemented edges are not modeled.
- Constants have D = B = 0 and ratio 0. Inessential variables are included.

That this model matches the usual definitions is argued in Section 3 of the note by reading the definitions. The cases n ≤ 2 are not part of the Lean statement. They are proved in the note and confirmed by `checks/check_o1_all_dimensions.py`.

## Reproduce

```sh
python3 -I -B checks/check_o1_all_dimensions.py   # a few seconds; standard library only
```

This exhausts all functions of at most three variables, including the tie at n = 2, and checks the arithmetic inequality of the proof for 4 ≤ n ≤ 200. It is a sanity check. The proof does not depend on it.

```sh
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get Mathlib.Tactic Mathlib.Data.Nat.Fib.Basic   # about 7 GB on disk
lake build O1UnrestrictedTree
for mod in O1PathCounts O1Unfolding O1ReachableSweep O1ParityLargeBudget O1ParityOBDD O1CanonicalEssentials O1CoordinateTreeTransport O1EssentialCompression O1CanonicalPresentation O1UnrestrictedTree; do
  lake env lean "$mod.lean"
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$mod"
done
```

This needs [elan](https://github.com/leanprover/elan), which installs Lean 4.32.2 from `lean-toolchain`. [lean/README.md](lean/README.md) describes the modules and [lean/FULL-VERIFICATION.txt](lean/FULL-VERIFICATION.txt) is the recorded output.

```sh
sh paper/build.sh      # pdfLaTeX from TeX Live 2026, three passes
```

The build fixes the PDF timestamp, so the same TeX Live release reproduces the PDF byte for byte.

```sh
PY=python3 ./verify_o1.sh                         # the earlier finite proof; a few minutes; needs numpy
python3 -I -B checks/independent_check.py         # about 40 s; standard library only
```

## Files

| File | Role |
|---|---|
| [paper/](paper/) | the typeset note with complete proofs, its source and build script |
| [O1-all-dimensions.md](O1-all-dimensions.md) | the general proof as first written on 12 December, before the Lean formalization |
| [lean/](lean/) | Lean 4 project and recorded verification |
| [checks/check_o1_all_dimensions.py](checks/check_o1_all_dimensions.py) | sanity check for the general proof |
| [note.md](note.md), [code/](code/), [results/](results/), [verify_o1.sh](verify_o1.sh), [checks/](checks/) | the earlier computer-assisted proof for 3 ≤ n ≤ 6 and its checks |

## Authorship, AI use and review

Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction. For this release Claude Code (Anthropic) typeset the note from `O1-all-dimensions.md`, wrote out the proofs in full, rechecked each step, compared the formal model with the Lean files, and replayed the Lean build and every script above. The folder's earlier README records that a second AI reviewer also read the general proof when it was written. None of this is a referee report. No human specialist has refereed the argument. Corrections and specific objections are welcome via [GitHub issues](https://github.com/mfflanag1/bitsandpieces/issues).

## Licence

Code is under the MIT License ([LICENSE](LICENSE)). Text is under CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).

## Historical record: the finite proof for 3 ≤ n ≤ 6

The sections below describe the computer-assisted proof for n ≤ 6 that preceded the general argument. They are kept as written, apart from heading levels and two sentences that pointed to the note. The general theorem does not depend on them.

### What was checked, and how (26 Nov 2026)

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

### Contents of the finite proof

- `note.md`: the November note for n ≤ 6.
- `code/`: the O1-relevant scripts from the source program, unchanged.
  - `worldB.py`, `verify_worldB.py`: DT and OBDD implementations.
  - `kernel5_base.py`: facts F1–F4.
  - `two_defect.py`: the two-defect table.
  - `verify_buckets.py`, `frontier5.py`, `cap5_exact.py`, `classify23.py`: the m = 5 caps and the classification.
  - `counterexample4.py`, `verify_counterexample4.py`: the n = 4 sweep.
  - `o1_search.py`: the n = 5, 6 near-parity hunts, which are a search and not part of the proof.
- `results/`: the stored outputs from August 2026, with `SHA256SUMS`.
- `checks/`: the independent check and the re-run logs.

### Not included, and why

- **The rest of the "missing-primitive" program.** This covers the barrier taxonomy, the glue primitive's other properties, the largeness-pincer metatheorem schema (a formulation, not a theorem), and the "ignition" computation. None of it is part of O1, so it is not included.
- **Full hand proofs of Lemma A, Proposition B and Theorems C–E.** These are in the source program's `SURVIVING_PRIMITIVE.md` §7.1, which is not copied; `note.md` restates what the theorem uses. The typeset note in `paper/` gives complete proofs of the general theorem and does not use them.
- **Prior art.** A human check has not been done of Knuth TAOCP §7.1.4, Wegener's 2000 monograph (chapters 2 and 4) and the full text of Wegener 1984. Automated searches found no statement of the exact maximum.
