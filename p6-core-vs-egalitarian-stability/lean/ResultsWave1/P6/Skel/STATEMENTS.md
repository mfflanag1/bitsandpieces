# P6 skeleton: Proposition 3 for all t, Corollary 1, and the remaining elementary statements

Paper: `publication_wave_2026-11-09/p6_note_mss/manuscript.tex` (line numbers below refer to
that file). Lean 4.32.1 + Mathlib, library `ResultsWave1`, directory `ResultsWave1/P6/Skel/`,
namespace `P6.Skel` (main theorems in `P6.Skel.Main`, sanity checks in `P6.Skel.Sanity`).
Conventions are those of the certified files `ResultsWave1/P6/*.lean` (see
`p6-core-vs-egalitarian-stability/lean/STATEMENTS.md`): players are `Fin 6`, paper player `i` is
index `i - 1`; the procedure is `P6.round`/`P6.IsTerminal`/`P6.EgalitarianStable`/`P6.claims`.
Nothing in `ResultsWave1/P6/*.lean` was changed.

## Layout and workflow

| File | Role | Frozen? |
|---|---|---|
| `Defs.lean` | definitions only, no proofs: affine arithmetic, symbolic procedure, interval checker, cited hypotheses, `genQ`, `ShiftRel`, `ssOrder` | yes (hash) |
| `L01_…` – `L31_…` | one lemma per file, proof `sorry` (L05 proved as the worked example) | statement frozen |
| `RayData00–02.lean`, `RayCert00–02.lean`, `RayData.lean` | GENERATED certificate for Proposition 3 (6 pieces) and its `decide +kernel` checks; fully proved | yes (hash) |
| `gen/gen_ray.py` | generator of the certificate (exact rational mirror of the Lean checker) | yes (hash) |
| `Main.lean` | the target theorems, assembled from the lemmas and the certificate; no `sorry` | yes (hash) |
| `Sanity.lean` | fully proved checks (below); imported by `Main` | yes (hash) |

* `lake build ResultsWave1.P6.Skel.Main` builds everything (about 35 s); the only warnings are
  `declaration uses 'sorry'` in the 30 unproved lemma files. The kernel checks of the
  certificate take about 10 s per chunk.
* `PILOT/check_lemma.sh ResultsWave1/P6/Skel/LNN_name.lean [--deps-may-sorry]` checks one lemma
  (frozen hashes; no forbidden tokens; statement equal to `PILOT/frozen/LNN_name.stmt`; module
  builds; frozen statement re-elaborates to the lemma's type in a clean file; `#print axioms`
  within {propext, Classical.choice, Quot.sound}; `--deps-may-sorry` gives a CONDITIONAL PASS
  when the only extra axiom is `sorryAx` from unfinished upstream lemmas). The hash list also
  covers the certified `P6/{Procedure,Game,Translations,Existence}.lean`, `lakefile.toml`,
  `lean-toolchain`, `lake-manifest.json`, `lemma_tools.py` and `MANIFEST.json`.
* `PILOT/MANIFEST.json`: per lemma `file, lemma_name, full_name, group, depends_on,
  difficulty_guess, hint`. Groups: `ray` (Proposition 3, L01–L21), `cor` (L22), `lemma`
  (Lemmas 2 and 3, relabelling: L23–L26, L31), `shift` (constant shifts, L27–L30).
* Regenerating the certificate: `python3 ResultsWave1/P6/Skel/gen/gen_ray.py` (`CHUNK=2` was
  used); `--dry-run` only prints the pieces.

## Target theorems (`Main.lean`)

| Lean | Paper | Lines | Fidelity |
|---|---|---|---|
| `proposition3` | **Proposition 3**, complete | 487–504 | as stated, every `t ≥ 0`: exact, monotone, superadditive, stable core (from the certified `vt_properties`); claims formula; stable iff `t = 0` |
| `prop3_claims` | Prop. 3, claims formula | 490–502 | as stated: `∃ k, IsTerminal (vt t) k ∧` the three displayed vectors on the closed ranges `[0,2/3]`, `[2/3,1]`, `[1,∞)` (overlapping at the endpoints, as in the paper). `k` is unique (`IsTerminal.unique`), so "its claims" is well defined |
| `prop3_stable_iff` | Prop. 3, last sentence | 503 | as stated, `t ≥ 0`. `t > 0` via Lemma 1 (`not_stable_of_claims_sum_gt`) and the gap; `t = 0` via `v_0 = w` and the certified `w_egalitarianStable` |
| `prop3_gap` | proof of Prop. 3 | 519–521 | `γ̂(t)(N) − v_t(N) = t, 1 − t/2, 1/2` on the three ranges (with `v_t(N) = 4 + 2t`) |
| `prop3_groups` | proof of Prop. 3 | 513–516 | on `(0,2/3)`, `(2/3,1)`, `(1,∞)`: three rounds, `P^1, P^2` = `{5,6}, {1,3,5,6}`; `{5,6}, {1,5,6}`; `{1,5}, {1,3,5,6}` (paper indices), i.e. groups `56∣13∣24`, `56∣1∣234`, `15∣36∣24` |
| `corollary1_six` | Corollary 1, existence | 447 | unconditional (Theorem 1's `v`, `v(∅) = 0`) |
| `corollary1` | **Corollary 1** | 441–452 | `IsLeast StableNotEgalSizes 6`, **under the cited hypotheses** `CitedEstevezFernandez2012` and `CitedDietzenbacher2021` |
| `exact_half_five`, `exact_half_minimal` | §2.3, last two sentences | 196–199 | `IsLeast ExactNotEgalSizes 5`, under `CitedBiswas1999` and `CitedDietzenbacher2021` (existence of `5` is unconditional: Mauri Masdeu's `u`) |
| `lemma3_general` | **Lemma 3**, general finite `Q` | 275–289 | replaces the certified two-generator version (`gen2_*`); see note 6 |
| `lemma2_full` | **Lemma 2**, both directions | 206–210 | `I(w+c) = I(w)+c`, `Core(w+c) = Core(w)+c` as set images; both "iff"s |
| `constant_shift` | §5, opening paragraph | 456–461 | for `c = (α,…,α)`: `w + c` egalitarian stable iff `w`; same terminal round; claims shifted by `α` (any `n`, any `α`) |
| `w_relabel` | text before (1) | 295–297 | in the order `(5,2,4,6,1,3)`, `U, V` read `(2,1,1,0,0,0)`, `(0,0,0,2,1,1)`, and `w` is `min(ssA, ssB)` after relabelling |

## What is assumed (Corollary 1 and §2.3): the cited hypotheses

They are Prop-valued structures in `Defs.lean`, labelled "cited", and appear only as explicit
premises of `corollary1` and `exact_half_minimal`. They are **not** proved and not formalized.
Games are `g : Finset (Fin n) → ℝ` with `g ∅ = 0` and `n ≥ 1` (the paper's games, l. 117–118).

| Structure | Field | Exact content | Source as cited |
|---|---|---|---|
| `CitedEstevezFernandez2012` | `stable_iff_large` | `∀ n, 1 ≤ n → n ≤ 5 → ∀ g, g ∅ = 0 → (HasStableCore g ↔ LargeCore g)` | Estévez-Fernández (2012), l. 448–449 ("for games with at most five players, the core is stable if and only if it is large"). Only `→` is used |
| `CitedDietzenbacher2021` | `egalitarianStable_of_large` | `∀ n, 1 ≤ n → ∀ g, g ∅ = 0 → LargeCore g → EgalitarianStable g` | Dietzenbacher (2021), Theorem 3.5, l. 66–67 and 449–450 |
| `CitedBiswas1999` | `large_of_exact` | `∀ n, 1 ≤ n → n ≤ 4 → ∀ g, g ∅ = 0 → IsExact g → LargeCore g` | Biswas et al. (1999), as recalled by Dietzenbacher (2021, §4), l. 70–73 and 196–199 |

The hypotheses are phrased with this repository's definitions `HasStableCore` (nonempty core,
every imputation outside the core dominated by a core allocation, l. 125–127), `LargeCore`
(Sharkey, l. 130–131), `IsExact` (l. 128–129) and `EgalitarianStable` (`P6/Procedure.lean`,
the procedure of l. 139–164 transcribed verbatim). A reviewer should confirm that these match
the definitions in the cited papers (in particular Dietzenbacher's "PES stable", which the note
identifies with egalitarian stability, l. 62–63).

## Lemmas

| File | Lemma | Paper step |
|---|---|---|
| L01 | `aff_eval` | evaluation of affine functions is additive, commutes with `/c` |
| L02 | `aff_eval_sum` | … and with finite sums |
| L03 | `vt_aff` | `v_t(S) = w(S) + t·|S ∩ {1,5}|`: every `χ` is affine in `t` (l. 512) |
| L04 | `chi_aff` | real `χ_i(S)` = evaluation of the symbolic `achi` |
| L05 | `nonnegOn_sound` | endpoint test for `≥ 0` — **proved (worked example)** |
| L06, L07 | `posOn_sound`, `eqOn_sound` | endpoint tests for `> 0` and `=` |
| L08 | `mx_of_mwValid` | a max witness gives `m_i` on the whole interval |
| L09, L10 | `mem_adm_of_inOK`, `not_mem_adm_of_clsOK` | admissibility / non-admissibility certificates ("finitely many comparisons of affine functions", l. 516–518) |
| L11 | `adm_eq` | `A^k` = the coalitions declared admissible |
| L12 | `step_eq` | one round of the procedure follows the symbolic state |
| L13 | `round_eq` | all rounds follow the symbolic trace |
| L14 | `piece_terminal` | the terminal round on a piece |
| L15 | `itv_meets` | the Boolean range tests are sound |
| L16 | `rayF_eval` | the symbolic formula vectors are the paper's vectors |
| L17 | `piece_claims` | the claims formula on one piece |
| L18 | `piece_groups` | the round groups on one piece (l. 513–516) |
| L19 | `cover_sound` | the pieces cover `t ≥ 0` |
| L20 | `vt_univ_zero` | `v_t(N) = 4 + 2t` (l. 520), `v_0 = w` |
| L21 | `ray_gap_algebra` | the three gaps (l. 520–521) |
| L22 | `v_u_empty` | `v(∅) = u(∅) = 0` |
| L23, L24 | `genQ_core`, `genQ_mono_superadd` | Lemma 3, general `Q` (l. 275–289) |
| L25, L26 | `translate_sets`, `translate_iff` | Lemma 2, sets and both directions (l. 206–219) |
| L27–L30 | `shift_chi_mx`, `shift_step`, `shift_round`, `shift_stable` | "every `χ_i^k(S)` and `m_i^k` shifts by `α`, so the admissible collections do not change" (l. 459–461) |
| L31 | `ss_relabel` | relabelling of `U`, `V` (l. 295–297) |

## Faithfulness notes (read these)

1. **Proposition 3 now holds for every real `t ≥ 0`** (`vt` is the certified real game
   `w + (t,0,0,0,t,0)` of `Translations.lean`). The seven `ray_*` spot checks are superseded but
   kept unchanged.
2. **Route differs from the paper's, the statement does not.** The paper checks affine
   comparisons on 37 intervals with a Python program (l. 540–543). Here a generic soundness
   argument (L01–L19) reduces the claim to a finite certificate on **6 pieces**: the points
   `0, 2/3, 1` and the open ranges `(0,2/3)`, `(2/3,1)`, `(1,∞)`. No subdivision is needed
   because a non-admissible coalition is certified by one member who gets strictly more in a
   fixed other coalition on the whole range (`Cls.outDom`), or by a strict sum gap (`outSum`),
   so argmax changes of players not fixed in that round never matter. The certificate is
   checked by `decide +kernel` (`RayCert*.lean`), not trusted from Python.
3. **"Its egalitarian claims"** is the claims vector at the terminal round `k̄`; `prop3_claims`
   asserts that `k̄` exists. On each closed range the paper's vector is asserted, so at
   `t = 2/3` and `t = 1` two formulas are asserted and agree.
4. **Groups** (`prop3_groups`) are stated through the cumulative fixed sets `P^1`, `P^2` and
   termination in round 3; the groups are the differences `P^1`, `P^2 \ P^1`, `N \ P^2`.
5. **Corollary 1** ("six is the smallest number of players") is `IsLeast` of the set of
   `n ≥ 1` for which some game with `g(∅) = 0` has a stable core and is not egalitarian stable.
   `n = 0` is excluded on purpose: with `N = ∅` Lean's procedure (nonempty admissible
   coalitions) makes the empty game non-stable, while the paper's `N = {1,…,n}` is nonempty.
   The existence half (`corollary1_six`) uses no hypothesis. The lower bound uses only
   `CitedEstevezFernandez2012.stable_iff_large` (direction `→`) and
   `CitedDietzenbacher2021`. The same pattern gives the §2.3 remark (`exact_half_minimal`),
   which the note presents as a consequence of results recalled by Dietzenbacher; the note
   claims nothing new for that half.
6. **Lemma 3** is stated for any nonempty `Q : Finset (Fin n → ℝ)` with common sum `τ`, with
   `genQ Q hQ S = min_{q ∈ Q} q(S)`; `genQ ∅ = 0` is included (the paper's games have
   `v(∅) = 0`). Monotonicity and superadditivity are proved from nonnegativity alone (no
   common-sum assumption), which is slightly stronger. `Sanity.genQ_pair` checks
   `genQ {A, B} = v`.
7. **Constant shift** (§5): stated for all `n`, all `α ∈ ℝ`, all games; `ShiftRel` records
   "same fixed players, fixed claims shifted by `α`". The shift of `χ_i^k(S)` is stated for
   `i ∈ S` (the only case the procedure uses).
8. **Relabelling** (`w_relabel`) certifies only the arithmetic of l. 295–297. That this is the
   game of Shellshear–Sudhölter's Example 4.3, and their statements about it, stay cited.
9. **Not formalized** (prior literature, or not elementary in this note): the cited theorems
   themselves; DBH's identity `Â = {S : γ̂(S) = v(S)}`, `γ̂ ∈ UC(v)` in general and DBH
   Lemma 3.2 (only the instance `γ̂ ∈ UC(v)` is certified, `claims_mem_upperCore`); Sharkey's
   "large ⇒ stable" (l. 131–132, cited, not used in any proof); the six-player games of van
   Gellekom et al.; the Python program of §6.
10. **Evidence that the decomposition is consistent.** `Main.lean` compiles from the lemma
    statements alone. `Sanity.lean` (fully proved, no `sorry`) checks that `vAff` equals the
    certified `vtq` at the seven old spot-check points; that the symbolic trace of every piece,
    evaluated at a rational point of it, equals the certified computation `round (vtq q) j`
    for every round (`q = 0, 1/3, 2/3, 4/5, 1, 3/2, 3`); that `F1a`–`F3a` agree with the old
    `claimsFormula`; that the checker rejects a piece moved to a wrong interval
    (`(0,1)`, `(2/3,∞)`, the `t = 0` trace at `1/2`); that the cited hypotheses are consistent
    with the certified `v_not_largeCore`; and that their premises and conclusions hold together
    on the one-player zero game.
