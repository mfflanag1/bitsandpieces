# Statement review: Coalition skeleton (`CoalitionSize/Coalition`, namespace `Coalition.Main`)

*Model review (a Claude session), 26 Nov 2026, not a human specialist review. Done on the
source project before the library was renamed from `ResultsEfx` to `CoalitionSize`; module
paths below use the new name. Follow-ups since the review: the WP witness of §4 is now
`Coalition.Sanity.wp_hypotheses_satisfiable` in `Sanity.lean`; the documentation drift of §5
is fixed in `note.tex` and `README.md`; the stale sentence of §3 note 10 is updated in
`STATEMENTS.md`; the project was built and the axioms audited (`BUILD_AND_AXIOMS.txt`).*

Paper:
`coalition-size-structured-technologies/note.tex` (661 lines, 26 Nov; the line numbers in
`STATEMENTS.md` match it). P9 = the 31 Oct 2026 manuscript in the author's archive (not public)
(§2 model, l. 184–267; §5 "A square-root lower bound for arity three", l. 1037–1238: Thm 5.1
`thm:projective`, Lemma 5.2 `lem:average`, Lemma 5.3, Cor 5.4 `cor:tail`, certificate form).
Read: `Defs.lean`, `DefsLadder.lean`, `Main.lean`, `Sanity.lean`, `STATEMENTS.md`, the
`kappa_ge` statement of `CertS2.lean`, `CoalitionSize/FanoK3.lean`, and the bridge lemmas L24, L26–L28. A grep finds no `sorry`, `admit`,
`native_decide` or `axiom` left in `Coalition/*.lean` (the words appear only in comments).
Nothing in the project was built. One scratch file (outside the project, see §4) was
elaborated with `lake env lean` against the existing `.olean`s.

**Verdict: YES-WITH-STATED-GAPS.** No mismatch found. The Lean now proves MORE than the note and
README say (symmetrisation and 13/9 are formalised), so their Lean wording is out of date (§5).

## 1. Definitions

| Lean | Paper | Assessment |
|---|---|---|
| `RProfile = Fin 5 → Fin 7 → ℝ`, `InBox` | `I_7`: 5 fully eligible owners, boxes `[0,1]^7` (l. 251–253; P9 l. 1067–1068) | Faithful. `M = 2`: `2M+1 = 5` owners, `2^{M+1}−1 = 7` resources |
| `FanoK3.onLine` | Fano lines `{a,b,a+b}` in `𝔽₂³`, resource `r` = vector `r+1` | Checked all 7 rows by hand: {1,2,3},{1,4,5},{1,6,7},{2,4,6},{2,5,7},{3,4,7},{3,5,6}. Faithful |
| `agg b S` | `b_S = Σ_{i∈S} b_i` (l. 125) | Faithful |
| `load`, `Feasible`, `F = sSup` | `F(c) = max{1·x : Ax ≤ c, x ≥ 0}` (l. 143, 252) | Faithful on `c ≥ 0` (nonempty via `x = 0`, bounded: `Sanity.bdd`). Every `F` in a main-theorem hypothesis is at `agg` of a box profile or of `δ ≥ 0`, so `sSup`'s junk value is never reached |
| `RAdmissible y κ` | nonneg rule, covers every coalition, `y_N ≤ κF(C)` (l. 126–128; P9 (2.3)–(2.4)) | Faithful; all `S` incl. `∅` and `N` |
| `DP s y`, `WP s y` | l. 128–135; P9 Def 2.1 | Faithful: `|S| ≤ s`, `0 ≤ δ ≤ b`, `δ = 0` off `S`, members with `δ_i = 0` allowed, `≤` direction right, `F(δ_S) = F(agg δ S)`. `s : ℕ` (the `s = ∞` case is not used) |
| `collSet`, `symGroup` | `GL(3,2) × S₅` (l. 260) | Faithful (`IsColl` = maps each line onto a line) |
| `ract g σ b j r = b (σ j) (g⁻¹ r)`, `symAvg` | P9 Lemma 5.2: `y^g(b) = σ_g⁻¹ y(gb)`, averaged | Faithful; old owner `i` is new owner `σ⁻¹ i`, matching `y_{σ⁻¹ i}(ract b)`. Same formula as `FanoK3.act` (`rfl` in L26) |
| `embed`, `BoolDP s` | 0/1 profiles; DP restricted to them | Internal bridge; derived from `DP s` by L24 (proved). Faithful restriction |
| `Q M` (ℚ) | `∏_{m=2}^M 2m/(2m−1)` (l. 204) | Faithful; `2m−1` is in ℚ, no ℕ subtraction |
| `B s` (ℚ) | `1 + 2(s−1)Q_h/(3h) · ((s−1)/s)^{s−h}`, `h = ⌈s/2⌉` (l. 206–207; P9 (5.6)) | Faithful: `h = (s+1)/2` in ℕ = `⌈s/2⌉`; `s − h` is ℕ but `h ≤ s` for `s ≥ 1`; `B 1 = 1` |
| `lad s m`, `ladP`, `ladderVal` | `k_m = min(s−1, 2m−2)`, `P_{M,s}`, `1 + 2(M−1)P_{M,s}/3` (P9 Cor 5.4 proof) | Faithful. I checked by hand that `ladderVal s s = B s` (factors `(2m−2)/(2m−1)` up to `h`, then `(s−1)/s`) |

## 2. Main theorems (`Coalition.Main`, 14)

| Paper | Lean summary | Verdict |
|---|---|---|
| P9 Lemma 5.2 on `I_7` (l. 158–163) | `symmetrisation`: `symAvg y` is `RAdmissible` with the same `κ`, `s`-DP, and invariant under `GL(3,2)×S₅` | WEAKER than P9 5.2 (only `I_7`; DP only, no WP clause; no "costly profile in the orbit" clause). Nothing downstream needs more, since WP ⇒ DP |
| (bridge, FanoK3 STATEMENTS) | `fanoK3_admissible`: restriction of `symAvg y` to 0/1 profiles satisfies `FanoK3.Admissible` | FAITHFUL (discharges FanoK3's `equiv` assumption) |
| Prop 3.4, first claim (l. 253–255) | `kappa_ge_eleven_tenths`: every `y` with `RAdmissible y κ`, `DP 1 y` has `11/10 ≤ κ` | FAITHFUL (`κ_1^DP(I_7) ≥ 11/10`, arbitrary rules) |
| Prop 3.4, WP (l. 255–256) | `kappa_ge_eleven_tenths_wp`: same under `WP 1` | FAITHFUL |
| Prop 3.4, `κ_2^DP(I_7) ≥ 13/9` (l. 256–257) | `kappa_ge_thirteen_ninths`: for `s ≥ 2`, `DP s` ⇒ `13/9 ≤ κ` | FAITHFUL (`s = 2` is the claim; `s > 2` is a stronger hypothesis) |
| table note "WP values equal DP values" (l. 295) | `kappa_ge_thirteen_ninths_wp` | FAITHFUL (immediate corollary; the note does not state `κ_2^WP(I_7) ≥ 13/9` in the Prop itself) |
| l. 255–257 | `fano_beats_ladder`: `B 1 < 11/10 ∧ B 2 < 13/9` | FAITHFUL |
| Thm 3.2 ladder / P9 Cor 5.4 proof | `ladder_bound`: from seed `1 ≤ 3q₁`, rungs `k_m q_{m−1} ≤ (k_m+1) q_m`, terminal `1 ≤ z+2q_M`, budget `z+2Mq_M ≤ κ`: `ladderVal M s ≤ κ` and `ladderVal M s ≤ B s` | WEAKER than Thm 3.2: scalar step only (the hypotheses are the conclusions of the unformalised geometry). The scalar claim is FAITHFUL to P9's "exact certificate form" rows |
| l. 206, 224–226 | `ladder_bound_B`: same hypotheses at `M = s` give `B s ≤ κ` | WEAKER (scalar only), as above |
| l. 224–226 ("maximised at `M = s` or `s+1`") | `B_is_ladder_max`: `∀ M ≥ 1, ladderVal M s ≤ B s`, equality at `M = s` | FAITHFUL (the `M = s+1` tie is not stated; not needed) |
| l. 207–209 | `B_values`: `B_1..B_6`, `B_12` as in the note | FAITHFUL (kernel `decide`; confirms the note's rationals) |
| l. 204 | `Q_facts`: `M ≥ 1 ⇒ Q_M = 4^M/(2·centralBinom M) ∧ √(3M+1)/2 ≤ Q_M` | FAITHFUL |
| l. 198 (`√(s/6) ≤ K_3^DP(s)`) | `B_ge_sqrt`: `s ≥ 1 ⇒ √(s/6) ≤ B_s` | WEAKER: scalar half only. The note does not state `B_s ≥ √(s/6)` itself (P9 gets `√(s/6)` from `(2/3)Q_M` at `M = ⌊(s+1)/2⌋`), but with the paper's `K_3^DP(s) ≥ B_s` it gives the headline |
| l. 207–208 | `B_asymptotic`: `B_s/√s → √(2π)/(3√e)` | FAITHFUL (a purely scalar claim; `s = 0` term irrelevant to the limit) |

## 3. Skeleton writer's concerns (`STATEMENTS.md`, notes 1–10)

1. All rules, full domain: confirmed. `y` is defined on all of `ℝ^{5×7}`, the conditions are imposed on box profiles only, and `b − δ` is automatically in the box. That is the same as a rule on the box. No continuity, anonymity or equivariance is assumed.
2. `F` as `sSup`: confirmed harmless (§1). Attainment is never used.
3. `κ_s(I_7)` vs `K_3(s)`: correct. Lean is instance-level. "Hence `K_3^X(s) ≥ …`" needs only that `I_7` is a finite packing institution of arity 3. This is true by inspection, but `K_r` is not in Lean. This is a stated gap.
4. `13/9` for all `s ≥ 2`, and WP: correct. It also covers the class-1 lower bounds (`4/3` at `s = 2`, `13/9` at `s = 3..5`). The "exact" primal entries and the class-2 values for `s = 3, 4, 5` are not formalised. This is a stated gap.
5. The `13/9` certificate: `CertS2.kappa_ge : FanoK3.Admissible y κ → BoolDP 2 y → 13/9 ≤ κ` is a plain finite statement; its hypotheses are discharged in `Main` from `RAdmissible` + `DP 2` via L16/L17/L19/L24/L26. No hidden assumption.
6. `thm:arity3` is scalar only: correct, and it is the main gap. Lean does not prove `K_3^DP(s) ≥ B_s` or `≥ √(s/6)`, nor the `(2/3)Q_M` branch, nor P9 Lemmas 5.2/5.3 for general `M`.
7. Ladder hypotheses: match P9's certificate rows exactly (`3q₁ ≥ 1`, `(k_m+1)q_m − k_m q_{m−1} ≥ 0`, `z+2q_M ≥ 1`, `κ − z − 2Mq_M ≥ 0`). `q ≥ 0` indeed follows (`q₁ ≥ 1/3`, then induction). They are labelled as hypotheses in the docstring and note 7. They are not cited theorems in disguise, because the theorem claims only the implication.
8. Asymptotics scope: agreed. `Θ(M^{1/4})`, `Θ_k`, `Ω_r` are full theorems, not formalised.
9. Other `checks/` certificates not formalised: agreed. `Sanity.fano_vs_ladder` compares only rationals for `s = 3..5`; it is not a certificate.
10. Evidence: still valid, but the sentence "none except L04 is machine-checked yet" is now stale. Every lemma file contains a proof, and the caller reports kernel and axiom checks done.

## 4. Traps

- **ℚ vs ℝ.** `Q, B, ladP, ladderVal` are in ℚ and cast to ℝ only where needed. The payments and `κ` are in ℝ. The ℕ subtractions are `s−1`, `m−1` and `s−(s+1)/2`, all guarded (`s ≥ 1`, `m ≥ 2`). No issue.
- **Fin off-by-one.** Owners `Fin 5`, resources `Fin 7`, lines `Fin 7`. Resource `r` is the vector `r+1`, as documented. `q : ℕ → ℝ` is indexed from 1. No issue.
- **≤ vs <.** `S.card ≤ s` and `≤` in DP/WP are correct. `fano_beats_ladder` is strict, as the note's `>` is.
- **Missing constraints.** None found. The box, unit profits, nonnegativity and coverage for all coalitions are all present.
- **Vacuity.** `Sanity.hypotheses_satisfiable` (pay everyone `F(C)`, `κ = 5`, `DP s` for every `s`) covers the DP theorems, and `Sanity.ladder_hyps_satisfiable` covers the ladder. **Sanity has no WP witness.** I supplied one in a scratch file (not in the project at the time; now added to `Sanity.lean`). It proves `F` superadditive on `c, c' ≥ 0`, then `yS_wp : ∀ s, WP s yS`, then `∃ y κ, RAdmissible y κ ∧ ∀ s, WP s y`. It elaborates against the built `Sanity.olean` with axioms `propext, Classical.choice, Quot.sound`. So the WP hypotheses are not vacuous. I recommend adding this lemma to `Sanity.lean`.
- **Cited theorems as hypotheses.** No main theorem takes a cited theorem as a hypothesis. `FanoK3.kappa_ge` and `CertS2.kappa_ge` are proved. The only "imported" content is the ladder inequalities in `ladder_bound`/`ladder_bound_B` (see note 7).

## 5. Documentation drift (not a Lean mismatch)

The note and README understate the Lean:
- note.tex l. 44–45 ("modulo the standard symmetrisation lemma, which is proved on paper");
- l. 69 ("CHECKED (Lean for 11/10)");
- l. 270–274 ("The Lean theorem assumes an equivariant rule … proved on paper, not in Lean. The value 13/9 … is not in Lean");
- the README bullet "**Lean**" and the "Not included" bullet "Lean for the 13/9 certificate … possible but not done".

The staged `lean/` folder holds only `FanoK3.lean`. It must receive `CoalitionSize/Coalition/` for the new claims to be checkable. (Done: `lean/` now holds the whole library.)

Proposed README gap wording:

> **Lean** (Lean 4.32.1 + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound`):
> Proposition 3.4 on the Fano institution `I_7` holds for arbitrary rules on the full real box
> domain: every nonnegative covering rule that is destruction-proof (or withholding-proof)
> for single owners has factor at least 11/10, and for coalitions of size at most `s`, `s ≥ 2`,
> at least 13/9. The `GL(3,2)×S₅` symmetrisation (P9 Lemma 5.2 on `I_7`) is proved in Lean,
> not assumed. Stated gaps: (i) the bounds are proved for the single institution `I_7`; the
> step to `K_3(1)` and `K_3(2)` (a supremum over arity-3 packing institutions) is by
> definition, and `K_r` is not defined in Lean. (ii) For Theorem 3.2 only the scalar part is
> formalised. From the ladder inequalities (seed `3q_1 ≥ 1`, rungs `(a_m+1)q_m ≥ a_m q_{m−1}` with
> `a_m = min(s−1, 2m−2)`, terminal `z+2q_M ≥ 1`, budget `z+2Mq_M ≤ κ`), Lean derives
> `κ ≥ 1+2(M−1)P_{M,s}/3`, which is at most `B_s`, with equality at `M = s`. Lean also proves the
> exact values of `B_s`, `Q_M = 4^M/(2·binom(2M,M)) ≥ ½√(3M+1)`, `B_s ≥ √(s/6)` and
> `B_s/√s → √(2π)/(3√e)`. That every `s`-DP rule on the projective instance over `𝔽₂^{M+1}`
> satisfies the ladder inequalities is a paper proof (P9 Thm 5.1, Lemmas 5.2–5.3 for general
> `M`), so `K_3^DP(s) ≥ B_s` and `K_3^DP(s) ≥ √(s/6)` are not Lean theorems. The branch
> `(2/3)Q_M` is not formalised. (iii) The "exact" (primal) entries of the Fano table and the
> class-2 values at `s = 3, 4, 5` are not formalised. (iv) No other result of the note is
> formalised.
