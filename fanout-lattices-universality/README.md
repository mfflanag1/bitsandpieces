# Fanout representations of finite lattices: universality, minimum rotations, good chains and width

**Maxwell Flanagan · 13 December 2026 · Preprint 1**

[Read the note (PDF)](paper/fanout-lattices.pdf) · [LaTeX source](paper/fanout-lattices.tex) · [Proof as first written](PROOF.md) · [Lean files](lean/) · [Thomas, arXiv:2404.02142v2](https://arxiv.org/abs/2404.02142v2)

Clayton Thomas introduced fanout lattices to describe the lattice of priority-neutral matchings. A fanout is a pair $(r,T)$ of a rotation and a nonempty set of rotations. It rules out every set of rotations that contains $r$ and misses $T$. The sets that survive form a lattice. Thomas's paper conjectures, just before its Section 4.3.1, that every lattice has such a representation once his good chain property is dropped. A fanout multigraph has finitely many rotations, so the question is about finite lattices.

**Status.** AI-assisted and not refereed by a human. No priority is claimed. The order-theoretic tools are classical and are credited in the note.

## What the note proves

1. **Universality.** Every finite lattice has a fanout representation. The rotations are its meet-irreducible elements.
2. **Minimum rotations.** Every representation needs at least as many rotations as the lattice has meet-irreducibles. At the minimum the admissible set family is unique up to relabeling. The rules may vary.
3. **Good chains.** A representation with Thomas's good chain property exists exactly when the number of meet-irreducibles equals the length of the lattice.
4. **Width without good chains.** Two tail elements per fanout always suffice. One suffices exactly for distributive lattices.
5. **Width with good chains.** For each $k\ge2$ the lattice of all subsets of $\{p,a_1,\dots,a_k\}$ except $\{p\}$ needs a tail of size $k$ in every good-chain representation.
6. **Matching markets.** These width examples are priority-neutral lattices of actual markets with $2k+3$ applicants.

## Three levels, kept apart

| Statement | About | Lean |
|---|---|---|
| 1, 2, 3 | set families and fanouts only | checked |
| 4, 5 | the width of fanout representations | not formalized |
| literal realization of any fanout family by disjoint swap rotations | rotations in a market, with the fanouts supplied as data, as Definition 4.13 allows | not formalized |
| 6 | priority-neutral lattices | not formalized. It relies on Thomas's Proposition 5.7. The cases $k=2,3$ are confirmed by enumeration |

**Not claimed.** The good chain criterion is about fanout lattices. It does not say which lattices are priority-neutral lattices. Thomas's Theorem 5.9 answers that with movement lattices, and his Proposition 5.10 shows that $N_5$ has a good-chain fanout representation and is not a priority-neutral lattice. Nothing here decides priority neutrality from raw preferences.

## What Lean checks

The five files in [lean](lean/) prove, with Lean 4.32.2 and a pinned Mathlib and using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`:

| Declaration | Statement |
|---|---|
| `FanoutLattice.canonical_raw_order_iso` | every finite bounded lattice is order-isomorphic to the family allowed by its canonical rules |
| `FanoutLattice.arbitrary_fanout_minimum` | any representation has at least as many coordinates as meet-irreducibles |
| `FanoutLattice.exists_coordinate_relabeling` | a representation with that many coordinates is the canonical code up to relabeling |
| `FanoutLattice.canonical_raw_good_iff_height_eq` | the canonical rules have a good order exactly when height equals the number of meet-irreducibles |
| `FanoutLattice.raw_good_any_presentation` | any representation with a good order forces that equality |

A rule in Lean is a pivot with a nonempty tail. A good order puts some tail element strictly before each pivot, which is Thomas's condition. The minimum theorem is stated for rules whose pivot is outside the tail, and `normalized_allows` shows that deleting the other rules does not change the family. The relabeling theorem is stated for the code map alone. The Lean files contain no matchings, preferences or priorities, and nothing about width.

## Reproduce

```sh
shasum -a 256 -c SHA256SUMS
node replay.cjs
```

The script needs Node.js and no packages. Expected output:

```
{"k":2,"applicants":7,"allFeasible":1536,"perfect":10,"priorityNeutralPerfect":7}
{"k":3,"applicants":9,"allFeasible":12904,"perfect":18,"priorityNeutralPerfect":15}
canonical basis: B3, M3, N5; sharp width: k=2..8
```

These are checks of examples. The theorems do not depend on them.

```sh
cd lean
lake exe cache get     # downloads the pinned Mathlib build, about 7 GB on disk
./replay.sh            # checksums, lake build, then leanchecker on each of the five modules
```

This needs [elan](https://github.com/leanprover/elan), which installs Lean 4.32.2 from `lean-toolchain`. `replay.sh` calls `sha256sum`; where that is missing, run `shasum -a 256 -c SHA256SUMS` and the remaining lines of the script by hand. [VERIFICATION.log](lean/VERIFICATION.log) is the recorded output.

```sh
sh paper/build.sh      # pdfLaTeX from TeX Live 2026, three passes
```

The build fixes the PDF timestamp, so the same TeX Live release reproduces the PDF byte for byte.

## Files

| File | Role |
|---|---|
| [paper/](paper/) | the typeset note, its source and build script |
| [PROOF.md](PROOF.md) | the proof as first written, unchanged |
| [INDEPENDENT_AUDIT.md](INDEPENDENT_AUDIT.md) | summary of a second check made during preparation, not an external referee report |
| [replay.cjs](replay.cjs) | exact finite checks |
| [lean/](lean/) | Lean 4 project, replay script and recorded log |

## Authorship, AI use and review

Maxwell Flanagan directed the work. It was produced with AI assistance. The [collection README](https://github.com/mfflanag1/bitsandpieces#readme) names the tools used across the collection (Anthropic Claude, OpenAI Codex, Google Gemini); the split for this folder is not recorded here. For this release Claude Code (Anthropic) typeset the note from `PROOF.md`, compared its definitions and the market with the text of Thomas's paper, wrote the Lean-scope section against the Lean files, and replayed every check above. OpenAI Codex clarified the scope of uniqueness at the minimum. No human specialist has refereed the argument. Corrections and specific objections are welcome via [GitHub issues](https://github.com/mfflanag1/bitsandpieces/issues).

## Licence

Code is under the MIT License ([LICENSE](LICENSE)). Text is under CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
