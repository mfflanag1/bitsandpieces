# Model review of the Lean statements: carrier threshold (Theorems 1 and 2)

This is a **model review**: a hostile statement review by an AI model, 26 Nov 2026, not a
human referee report. Read-only, no builds. At review time the compiled `Main` was newer than
every source, and the development-time frozen statement hashes (not shipped) all checked OK.
No `axiom`, `opaque`, `native_decide` or `implemented_by` appears in `Carrier.lean` or
`CarrierSkel/*.lean`. File paths below refer to the original library `ResultsCoop`, now renamed
`CarrierThreshold` with no other change to any statement.

The paper sources are:
- the author's unpublished archive manuscript (`sections_leximin.tex`, not included), l. 646–1338: the definitions of γ_S and η_S (l. 650–657),
  Prop. `lx-codimension-one-uniform-lift`, Prop. `lx-quantitative-pair`,
  Cor. `lx-quantitative-through-four`, Prop. `lx-quantitative-through-five`, and
  Prop. `lx-quantitative-through-six`;
- `note.md`, Theorems 1 and 2.

**Verdict: YES-WITH-STATED-GAPS.** No mismatches.

## 1. Definitions

| Lean | Paper | Verdict |
|---|---|---|
| `Carrier.Core w` | `x(N)=v(N)`, `x(T) ≥ v(T)` for all `T` | FAITHFUL |
| `Carrier.Exact w`: `∀ T ∃ x ∈ Core, x(T) = w T` | `v(T) = min_{Core} x(T)` | FAITHFUL (equivalent) |
| Game `w : Finset (Fin n) → ℝ`, with no `w ∅ = 0` | TU game with `v(∅)=0` | FAITHFUL. `Exact` at `T = ∅` forces `w ∅ = 0`, so the class of games is the same. |
| `slack w ψ T = ψ(T) − w(T)` | `s_ψ(T)` | FAITHFUL |
| `carrierDiffs`: `C ⊆ S`, `C` nonempty, `C ≠ S`, value `slack(Sᶜ∪C) − slack(C)` | the set minimised in γ_S | FAITHFUL. γ_S is its `IsLeast`. |
| `etaSet`: `{x(S) − ψ(S) : x ∈ Core, x ≥ ψ on S}` | the set maximised in η_S | FAITHFUL. η_S is its `IsGreatest`. |
| `CI w ψ S`: `∃ t ∈ etaSet, ∃ g ∈ carrierDiffs, g ≤ t` | (CI) `η_S ≥ γ_S` | FAITHFUL (see §3, note 1) |
| `padGame h w T = w(restr h T)`, `padAlloc` (zero extension), `padSet` (`castLE` image) | null-player extension; `a` and `b` extended by zeros | FAITHFUL. `min{0, a'(T), b'(T)} = v(T ∩ N_old)`, and `padAlloc` indexes by `val`, which agrees with `castLE`. |

Everything is over ℝ. The comparison is the non-strict `g ≤ t`, as in the paper's `≥`.
"Proper non-singleton" is `S ≠ univ ∧ 2 ≤ S.card`. Paper player `i` is Lean player `i−1`.
`Carrier.S = {0,1,2}` is the paper's `{1,2,3}`, and `a`, `b`, `φ = a/4` agree entry by entry.

## 2. Main theorems

| Paper label | Lean summary | Verdict |
|---|---|---|
| Prop. `lx-quantitative-through-six` / note Thm 1 | `carrier_ineq_le_six`: for every `n ≤ 6`, every exact `w`, every `ψ ∈ Core`, and every proper `S` with `|S| ≥ 2`, `CI` holds | FAITHFUL |
| same, extremal form | `carrier_ineq_le_six'`: `IsLeast γ ∧ IsGreatest η → γ ≤ η` | FAITHFUL. The attainment of η is a hypothesis; the existential form above does not need it. |
| Cor. `lx-quantitative-through-four` (`\|S\|=2`) / Prop. `lx-quantitative-pair` | `carrier_ineq_pair`: every `n`, `|S| = 2`, `S ≠ univ`, gives `CI` | FAITHFUL to the corollary. WEAKER than the Prop.: the uniform split `x_i − ψ_i ≥ γ/2` and the sharpness of the constant are not stated. |
| Cor. `lx-quantitative-through-four` (`\|P\|=1`) / Prop. `lx-codimension-one-uniform-lift` | `carrier_ineq_codim_one`: every `n`, `|S| ≥ 2`, `|Sᶜ| = 1`, gives `CI` | FAITHFUL to the corollary. The uniform lift (UL) is proved as the helper `codim_one_mem_core` (L25), but `Main` does not export it. |
| note Thm 2 (paper §3) | `carrier_fails_ge_seven`: for every `n ≥ 7`, the padded `min{0,a,b}` is exact; `0` and `padAlloc φ` are core points; padded `S` is proper with 3 elements; `γ=1, η=0` at `0`; `γ=3/4, η=0` at `a/4` | FAITHFUL, except that "`a/4` is the normalized-Lmin point" is not stated. |
| note "fails for n ≥ 7" | `carrier_not_ci_ge_seven`: `∃` exact `w`, `ψ ∈ Core`, proper `S` with `|S| ≥ 2`, `¬CI` | FAITHFUL |
| note "six is the exact threshold" | `carrier_threshold`: the conjunction of both directions | FAITHFUL |

## 3. The statement writer's concerns

1. **Form of (CI).** The concern is correct, and the form is faithful. For `|S| ≥ 2` the set
   `carrierDiffs` is finite and nonempty, so `CI ⇔ ∃ t ∈ etaSet, t ≥ γ`. When η is attained,
   as the paper asserts, that is exactly `η ≥ γ`.
   - In the positive direction, `CI` asks for an attained gain `t ≥ γ`. That is at least as
     strong as `sup η ≥ γ`.
   - In the negative direction, `¬CI` is derived from the proved `IsLeast`/`IsGreatest` values,
     so attainment is never assumed there.
   - The primed form's hypotheses are satisfiable. `carrier_fails_ge_seven` exhibits both
     extrema; for `n ≤ 6`, the zero game has both.
2. **Games without `w ∅ = 0`.** Harmless, as shown in §1.
3. **Proof differences (a)–(e).** These affect only the proofs; the statements are unaffected.
   (c) means that Lemma 6's "unique exceptional orbit" and its bound `2γ` are **not**
   formalized. Only "some carrier coalition has weight ≥ μ" is. That is enough for Theorem 1,
   but the README must not say that Lemma 6 as stated in the note is formalized.
4. **Theorem 2 for `n ≥ 7` and Lmin.** The gap is correct and real.
   - There is no Lean definition of Lmin or the leximin selector at any `n`.
   - At `n = 7`, the old file has only the three stage bounds (`stage1`–`stage3`, `φ_gains`).
   - For `n > 7`, the Lmin claim has no Lean support. Only γ, η, exactness and core
     membership at `padAlloc φ` are proved.
5. **Mild strengthenings.** Correct. `carrier_ineq_pair` keeps `S ≠ univ`; that costs nothing,
   since the paper requires `S` proper.
6. **Not formalized.** The following are not formalized, and the list is accurate:
   - Lemma 1's scaling (it is not needed);
   - the robust family and core-structure remarks;
   - prior art.

   I add two items:
   - the paper's five-player strengthening to totally balanced games;
   - the pair bound's uniform split and its sharpness.

   The note does not claim the totally balanced strengthening either.
7. **Sanity checks.** They are adequate.
   - `sanity_not_ci_seven` and `sanity_ci_trivial` show that `CI` is neither always true nor
     always false.
   - The Theorem 1 hypotheses are inhabited: the zero game is exact, as in `sanity_ci_trivial`.
   - The Theorem 2 hypotheses are proved, not assumed.

## 4. Traps

| Trap | Finding |
|---|---|
| ℚ vs ℝ | ℝ throughout. The ℚ tables are cast through `ssum_cast`, and that is internal to the proof. |
| Fin off-by-one | None. The indexing is checked above, and `padSet` has `card = 3` (proved). |
| ≤ vs < | `g ≤ t` matches the paper's `≥`. `IsCert` uses `< γμ`, which is correct for the dual of "gain ≥ γ is infeasible". |
| Missing constraints | None in `Core`, `Exact`, `carrierDiffs` or `etaSet`. |
| Vacuous hypotheses | None (see §3, item 7). |
| Cited theorems taken as hypotheses | None. Farkas is proved from Mathlib (`ProperCone.hyperplane_separation_point`). Lemma 6's finite step is a `decide +kernel` table. |

## 5. What the new Lean adds over the certified `Carrier.lean`

| | Old `Carrier.lean` | New `CarrierSkel` |
|---|---|---|
| Definitions | `Core`, `Exact`, `slack`, `carrierDiffs`, `etaSet` | Reuses them unchanged (the hash matches). |
| Theorem 2 | Only `n = 7`: exact, `γ/η` at `0` and at `a/4`, plus the Lmin stage bounds `stage1`–`stage3` | Every `n ≥ 7`, via null padding (`carrier_fails_ge_seven`, `carrier_not_ci_ge_seven`). This replaces the Python check, which went only to `n = 12`. |
| Theorem 1 | Absent | Fully formalized for `n ≤ 6` (`carrier_ineq_le_six`); `|S|=2` and `|P|=1` for every `n`; the threshold as one theorem. |
| How Theorem 1 is proved in Lean | — | LP duality is formalized, not cited. Lemma 6 is formalized in a weaker form, checked by a kernel-checked 120 + 364 entry certificate table. The 5-player case uses null padding. |

## 6. README gap wording (whole carrier Lean, old and new)

> **Lean.** `Carrier.lean` and `CarrierSkel/` (Lean 4.32.1 + Mathlib; axioms
> `propext, Classical.choice, Quot.sound` only; no `sorry`) prove:
> - Theorem 1 for every exact game with at most six players, in the existential form "some core
>   point weakly improving every member of S gains at least γ_S(ψ)". This is equivalent to
>   η_S ≥ γ_S, since η_S is attained.
> - The cases |S| = 2 and |N∖S| = 1 in every dimension.
> - Theorem 2 in every dimension n ≥ 7: exactness, and (γ, η) = (1, 0) at 0 and (3/4, 0) at the
>   padded a/4.
>
> **Not formalized:**
> - (i) The definition of Lmin, and hence the claim that a/4, or its zero extension, is the
>   normalized-Lmin point. At n = 7 only the three Maschler stage bounds are checked; for
>   n > 7 nothing about Lmin is checked.
> - (ii) Lemma 6 as stated, that is, uniqueness of the exceptional (4,2) orbit and its cost
>   bound 2γ. Lean proves only the weaker fact that every independent three-level dual vertex
>   puts weight ≥ μ on a carrier coalition, which is all Theorem 1 needs.
> - (iii) The uniform splits: each member of S raised by γ/2 when |S| = 2, or by γ/|S| when
>   |N∖S| = 1. The second is proved only as an internal lemma.
> - (iv) The attainment of η_S; the extremal form takes it as a hypothesis.
> - (v) Lemma 1's scaling, the robust family and core-structure remarks of §5, and the archive's
>   five-player strengthening to totally balanced games.

The README sections that this makes stale should also change:
- "Lean for Theorem 1 … not done" should be deleted.
- "Lean-certified at n = 7" (in the status line and in note Thm 2) should become "for all n ≥ 7".
- "Full proof of Lemma 6" should say that the written case analysis is still missing, but
  Theorem 1 is now kernel-checked without it.
