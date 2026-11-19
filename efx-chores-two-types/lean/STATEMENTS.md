# Lean statements: EFX for chores with two agent types and two costs

Lean 4.32.1 with Mathlib (`v4.32.1`, commit pinned in `lake-manifest.json`). Build from this
directory with `lake build`. To print the axioms, run `lake env lean AxiomsEFX.lean`. The output
is saved in `axioms_output.txt`.

**Status.**
- Every theorem below is machine-checked.
- There is no `sorry`, no `admit`, no `native_decide` and no new axiom.
- `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`, or a subset of them.

The formal statements cover the finite and elementary steps of the proof listed here. They do not
cover the whole of Theorem 1. The section "Not formalized" lists the rest.

Notation follows the paper. Scale the lower cost to 1 and write `r = β/α`. The chores are:
- `H`: costs `r` to both groups;
- `X`: costs 1 to group A and `r` to group B;
- `Y`: costs `r` to group A and 1 to group B.

A bundle is a `List Item`. `bcost r nat P` is its cost to an owner whose cost-one chore is `nat`.
EFX for chores means: deleting any one chore from the owner's bundle leaves a cost no larger than
the cost of every other bundle.

## 1. The supplement file, unchanged: `ResultsWave3/EFX/G3MixedCover.lean`

This file is byte-identical to `supplement_src/verification/G3MixedCover.lean` (SHA-256
`a7bdc12f6ffccad171af0c886ad249e1b40eebc390859cda3d19e63006efe425`). It is also identical to
the copy inside the upload ZIP. It imports only `Std`. It builds both inside the lake project
and as a standalone `lean` file.

| Lean name | Mathematical content | Axioms |
|---|---|---|
| `G3Mixed.Fits` | The two inventory tables in the proof of Lemma 6: seat bounds and interval bounds for columns `T = r` and `T = r + 1`. `i` first-group H-owners, `c = h - i` second-group H-owners, and `f` of those take a foreign `R`. | (definition) |
| `G3Mixed.capacity_cover` | The integer arithmetic of Lemma 6 (Capacity). Under the lemma's hypotheses and the width condition (3), some column and some `i`, `f` satisfy `Fits`. | standard |
| `G3Mixed.orient` | The normalisation at the start of Section 5. After the marking rule, `U = x - s ≥ 0`, `0 < V = y - s < 3b`, and `V ≥ b` forces `h > a` and `V < 3b - s`. | standard |
| `G3Mixed.marks` | The counting step of Lemma 5 (`T - (b-1) ≥ y`), as a one-line inequality. | `propext`, `Quot.sound` |
| `G3Mixed.table`, `affineOK`, `tableOK` | Table 1 as lists of bundles (`R = X`, `S = Y`), and a Boolean check that every deletion inequality is affine in `r` with nonpositive slope and holds at `r = 2`. | (definitions) |
| `G3Mixed.all_table_removals` | `tableOK = true`, by `decide`. It covers both columns, both owner groups, and padding by zero or one uniform `X`. | none |

**Model audit of the supplement file** (a model review, not a referee report):
- The file proves what the paper says it proves: "the integer capacity argument and the local
  cost inequalities for the mixed bundles". No error was found.
- Two links were left to the reader:
  - the semantic meaning of the Boolean `tableOK`, i.e. that it implies the real inequalities
    for every `r ≥ 2`;
  - the step from `Fits` to an actual set of bundles.
  Both are now proved (Section 2).
- `marks` is a trivial inequality and carries none of the content of Lemma 5. The whole of
  Lemma 5 is now proved (`EFXMarking.marking`).

## 2. New files

### `ResultsWave3/EFX/Greedy.lean`: the scheduling rule (Section 2, "Reductions")

| Lean name | Mathematical content |
|---|---|
| `EFXGreedy.Greedy` | A run of the rule "assign chores in the given order, each to a bundle of least current load". Ties are broken arbitrarily: this is an inductive relation, not a function. |
| `EFXGreedy.Greedy.efx` | With nonnegative costs listed in nonincreasing order, every run gives an EFX allocation for the single cost row. |

### `ResultsWave3/EFX/Frame.lean`: Lemma 3, and the meaning of the table check

| Lean name | Mathematical content |
|---|---|
| `EFXFrame.frame` | **Lemma 3 (Single chores and pairs)**, proved for any real `r ≥ 1`. Hypotheses: a partial allocation of native items in which every owner's cost exceeds every rival's by at most 1, and every `H` recipient is at least as large (by cardinality) as every pair recipient. Adding `H` to the bundles in `S` and `XY` to the others keeps the unit bound and gives EFX. |
| `EFXFrame.unit_imp_efx` | The unit bound implies EFX, because every chore costs at least 1. |
| `EFXFrame.uniform_add` | Adding the same inventory to every bundle preserves the unit bound. |
| `EFXFrame.affineOK_sound` | If `affineOK` returns `true`, the cost inequality holds at every real `r ≥ 2`. |
| `EFXFrame.table_affine` | `all_table_removals` unpacked into explicit quantifiers. |
| `EFXFrame.table_efx` | For every column, owner group, owned bundle and rival bundle of Table 1, and every deleted chore, the owner's cost after the deletion is at most the rival's cost. This holds for every real `r ≥ 2`, with or without one padding `X`. |
| `EFXFrame.table_efx_rounds` | The same for any number `p` of uniform `R` rounds (the restore step in the completion of the proof). This proves the cancellation argument from the one-pad check. |

### `ResultsWave3/EFX/Capacity.lean`: Lemma 6 with explicit bundles

| Lean name | Mathematical content |
|---|---|
| `EFXCapacity.lemma6` | **Lemma 6 (Capacity)**, in natural numbers, under the paper's hypotheses (`h = n - s ≥ j`, `s ≥ 1`, `0 ≤ v < j`, `ℓ < n`, `g, j ≥ 1`, and (3)). One column of Table 1 holds `g` first-group bundles and `j` second-group bundles. All of them are table bundles of that column, and together they contain exactly `h` chores `H`, `s + ℓ` chores `R` and `s + v` chores `S`. This is the paper's "each interval is sufficient over the integers", made explicit. |
| `EFXCapacity.lemma6_efx` | The same allocation is EFX for every real `r ≥ 2`, for both groups. This also holds after any number of uniform `R` rounds are added. |

### `ResultsWave3/EFX/Marking.lean`: Lemma 5

| Lean name | Mathematical content |
|---|---|
| `EFXMarking.Reach` | The filling process of Lemma 5, in counts. `T` seeded piles (A-cost `r`) and the other piles start with no `X`. Each step adds one `X` to a pile of least A-cost. |
| `EFXMarking.Reach.inv` | For `r ≥ 2`, every reachable state satisfies three invariants: (1) A-EFX; (2) the seeded piles' `X` counts differ by at most 1; (3) a seeded pile with `k ≥ 1` copies of `X` is beaten by every unseeded pile, which holds at least `k + 1` copies. |
| `EFXMarking.marking` | **Lemma 5 (Marking).** Give the `b` shortest seeded piles to `B` and the rest to `A`. Mark `y` seeds on piles of size at least `K` as `Y`, where `K` is the largest size given to `B`; the other seeds become `H`. The allocation is EFX for every owner. Hypotheses: `r ≥ 2`, `1 ≤ b ≤ T` and `y ≤ T - (b - 1)`; the paper gets the last from `h ≥ b`. |

**Observation from formalizing Lemma 5.** The EFX conclusion does not use `h + x + y > 2n`. In
the proof, that hypothesis serves only the side remark that unseeded piles are nonempty when
`k = 0`. This is not an error. The formal statement is simply slightly more general.

## Not formalized, and why

- **Lemma 4 (Quota) and Appendix A.** Both depend on the internal case structure of the two-chore
  algorithm of Aziz, Lindsay, Ritossa and Suzuki (Sections 5.1–5.3 of their full version).
  Formalizing that would mean formalizing their algorithm.
- **The reductions of Section 2.** These are the `D` chores via the insertion lemma of Kobayashi,
  Mahara and Sakamoto, their Theorems 3.1 and 4.1, the He–Tao construction for `r ≤ 2`, and the
  two-chore-type case. All are external results.
- **The glue of the final case analysis.** This covers:
  - the orientation choice beyond `orient`;
  - the "both inventories large" balancing step of Section 4;
  - the restore of `H` rounds;
  - the assembly into Theorem 1.
  These are elementary, but stating them faithfully needs a full allocation model with both
  populations, and that was beyond the half-day budget.
- **Corollary 2.** It depends on the He–Tao counterexamples.
