# Statement review: P6 skeleton (`ResultsWave1/P6/Skel`, namespace `P6.Skel.Main`)

Reviewer brief: `results_repo_staging_2026-11-26/REVIEW_BRIEF.md`. Paper:
`publication_wave_2026-11-09/p6_note_mss/manuscript.tex` (566 lines, dated 20 Nov; the line
numbers in `Skel/STATEMENTS.md` match it). Read: `Skel/Defs.lean`, `Skel/Main.lean`,
`Skel/Sanity.lean`, `Skel/STATEMENTS.md`, the certified `P6/{Procedure,Game,Translations}.lean`,
the `existence` statement in `P6/Existence.lean`, and the earlier map
`p6-core-vs-egalitarian-stability/lean/STATEMENTS.md`. Nothing was built. A grep finds no
`sorry` tactic left in `Skel/*.lean` (the word appears only in comments).

**Verdict: YES-WITH-STATED-GAPS.** I found no mismatch.

## 1. Definitions

| Lean | Paper | Assessment |
|---|---|---|
| game `Finset (Fin n) → ℝ`, players `Fin n`, paper `i` = index `i-1` | l. 117–118, `v : 2^N → ℝ`, `v(∅)=0` | The general definitions do not require `v ∅ = 0`; it is added wherever it matters (`Cited*`, `StableNotEgalSizes`, `ExactNotEgalSizes`, `genQ ∅ = 0`, `v_u_empty`). The concrete games `v, w, u, v_t` are `gen2` minima, so their worth at `∅` is 0. Faithful |
| `xs`, `UpperCore`, `Core`, `Imputation` | l. 118–123 | Faithful |
| `Dominates v x y S` | l. 123–125 | Nonempty `S`, strict on `S`, `x(S) ≤ v(S)`. It omits "`x, y ∈ I(v)`", but `HasStableCore` quantifies only over imputations `y` and core allocations `x`, which are imputations. Faithful |
| `HasStableCore` | l. 125–127 | Nonempty core, and every imputation outside the core is dominated by a core allocation. Faithful |
| `IsExact`, `LargeCore`, `IsMonotone`, `IsSuperadditive` | l. 127–134 | Faithful. Biswas et al.'s exactness (local copy, l. 144) and Sharkey's largeness are the same |
| `chi`, `mx`, `adm`, `step`, `round`, `IsTerminal`, `EgalitarianStable`, `claims` | §2.2, l. 139–164 | A verbatim transcription. `P^k = ⋃ A^k` (this round only), as in the paper. `EgalitarianStable` means that a terminal round exists and `N ∈ A^{k̄}`; the paper gets existence from DBH Lemma 3.2, and every concrete use proves `IsTerminal`. When `S ⊆ P`, division by 0 is harmless, because then no `i ∈ S \ P` exists. Faithful |
| `translate w c` | l. 202–203 | `S ↦ w(S) + c(S)`. Faithful |
| `vt t = gen2 (U + c(t)) (V + c(t))`, `ct t = (t,0,0,0,t,0)` | l. 488–489 | Equal to `w + c(t)` (`vt_eq_translate`). Faithful |
| `rayF1/2/3` | l. 490–502 | Checked entry by entry against the display. Faithful |
| `genQ Q hQ S = min_{q∈Q} q(S)` | Lemma 3, l. 275–277 | Faithful |
| `ssOrder = ![4,1,3,5,0,2]`, `ssA`, `ssB` | l. 295–297 | Order (5,2,4,6,1,3). I recomputed `U, V` in this order by hand: (2,1,1,0,0,0) and (0,0,0,2,1,1). Faithful |
| `StableNotEgalSizes`, `ExactNotEgalSizes` | Cor. 1, §2.3 | `n ≥ 1`, and some game with `g ∅ = 0` has the property. Faithful (the paper's `N` is nonempty) |
| `Cited*` structures | l. 448–450, 66–67, 70–73, 196–199 | See §4 |

## 2. Main theorems (`P6.Skel.Main`, 14)

| Paper | Lean summary | Verdict |
|---|---|---|
| (auxiliary) `piece_of` | every `t ≥ 0` lies in a checked certificate piece | internal; not a paper claim |
| Prop. 3, claims (l. 490–502) | `prop3_claims`: for `t ≥ 0`, `∃ k, IsTerminal (vt t) k`, and the claims equal `rayF1/2/3` on the closed ranges `[0,2/3]`, `[2/3,1]`, `[1,∞)` | FAITHFUL (`k` is unique by `IsTerminal.unique`) |
| proof of Prop. 3 (l. 519–521) | `prop3_gap`: `γ̂(N) − v_t(N) = t, 1−t/2, 1/2` on the closed ranges, for any terminal `k` | FAITHFUL |
| Prop. 3, last sentence (l. 503) | `prop3_stable_iff`: for `t ≥ 0`, `EgalitarianStable (vt t) ↔ t = 0` | FAITHFUL |
| proof of Prop. 3 (l. 513–516) | `prop3_groups`: on the three open ranges, terminal round 3 and `P^1, P^2` = `{5,6},{1,3,5,6}`; `{5,6},{1,5,6}`; `{1,5},{1,3,5,6}` | FAITHFUL (groups 56∣13∣24, 56∣1∣234, 15∣36∣24) |
| **Prop. 3** (l. 487–504) | `proposition3`: exact, monotone, superadditive, stable core, plus the claims and stability results above | FAITHFUL |
| Cor. 1, existence | `corollary1_six`: `6 ∈ StableNotEgalSizes`, unconditional | FAITHFUL |
| **Cor. 1** (l. 441–452) | `corollary1`: `IsLeast StableNotEgalSizes 6` under `CitedEstevezFernandez2012` and `CitedDietzenbacher2021` | FAITHFUL, conditional on cited theorems (a stated gap) |
| §2.3, existence | `exact_half_five`: `5 ∈ ExactNotEgalSizes` (Mauri Masdeu's `u`), unconditional | FAITHFUL |
| §2.3 (l. 196–199) | `exact_half_minimal`: `IsLeast ExactNotEgalSizes 5` under `CitedBiswas1999` and `CitedDietzenbacher2021` | FAITHFUL, conditional (a stated gap) |
| **Lemma 3** (l. 275–289) | `lemma3_general`: any nonempty finite `Q` with common sum `τ` gives `genQ ∅ = 0`, `genQ N = τ`, `Q ⊆ Core`, exactness, and (if `Q ≥ 0`) monotone and superadditive | FAITHFUL (adds `genQ ∅ = 0`) |
| **Lemma 2** (l. 206–210) | `lemma2_full`: `I(w+c) = I(w)+c`, `Core(w+c) = Core(w)+c` as set images; exactness ↔ and stable core ↔ | FAITHFUL |
| §5 opening (l. 456–461) | `constant_shift`: for all `n, g, α`, `EgalitarianStable (g+α) ↔ EgalitarianStable g`; for each terminal `k` of `g`, `k` is terminal for `g+α` and the claims shift by `α` | FAITHFUL (slightly stronger: also gives the terminal round and the claims). DBH's statement about the *solution* stays cited |
| l. 295–297 | `w_relabel`: `ssOrder` is bijective, `U∘ssOrder = ssA`, `V∘ssOrder = ssB`, and `w(image S) = min(ssA(S), ssB(S))` | FAITHFUL for the arithmetic. "This is Shellshear–Sudhölter's game" stays cited |

Covered by the earlier certified files, for completeness:
- Lemma 1, Prop. 2, Thm 1, Cor. 2 and Table 1/(3): FAITHFUL.
- Prop. 1 (`existence`) is slightly STRONGER: it drops "nonempty core", and the proof does not need it.
- Lemma 4 (`pair_bounds`) is RESTATED in the form that the proof of Theorem 1 uses.

## 3. Skeleton writer's concerns (`Skel/STATEMENTS.md`, notes 1–10)

1. Prop. 3 for every real `t ≥ 0`: confirmed. `vt` is the certified real game.
2. The route differs, the statement does not: confirmed. Main states only real-procedure facts about `vt t`. The certificate machinery (`Aff`, `Itv`, `pieceOK`) appears in no main statement except the auxiliary `piece_of`. `checker_not_vacuous` and `trace_agrees` are good evidence, but faithfulness does not depend on them.
3. "Its claims" at the terminal round, with two formulas asserted at `t = 2/3` and `t = 1`: correct. I checked that they agree (F1(2/3) = F2(2/3) = (1, 2/3, 1, 2/3, 4/3, 4/3); F2(1) = F3(1) = (3/2, 1/2, 1, 1/2, 3/2, 3/2) = Theorem 1's claims).
4. Groups via `P^1`, `P^2` and terminal round 3: equivalent to the paper's group notation.
5. `n ≥ 1` in Cor. 1: justified. The paper's `N` is nonempty. With `n = 0`, Lean's `EgalitarianStable` is false, so 0 would wrongly enter the set. The direction used and the hypotheses are as described.
6. Lemma 3 with monotonicity from nonnegativity alone: the main statement still takes `hτ` in scope, so it is exactly the paper's statement.
7. Constant shift: the `χ` shift is stated only for `i ∈ S` (inside L27). The main theorem does not depend on this restriction. Fine.
8. Relabelling: arithmetic only. Agreed, and it must be listed as a gap.
9. The list of unformalized items is complete. Add one item: the equivalence "egalitarian stable ⇔ the solution is a core allocation" (DBH p. 184), because the solution is not defined (see §4).
10. Consistency evidence: `g1_facts` shows only that the premises and conclusions of the cited theorems can hold together on one game. It does not show that the hypotheses are consistent, and nothing can short of proving them. `cited_D_consistent` agrees with `v_not_largeCore`. No certified game contradicts a cited hypothesis: `v` has 6 players and `u` is exact with 5.

## 4. Traps

- **ℚ vs ℝ.** Every main statement is over ℝ. ℚ appears only in `Aff` coefficients and in certified ℚ games transferred through `castGame` (`egalitarianStable_cast`, `vtq_cast`). OK.
- **Fin off-by-one.** I checked every paper coalition in `prop3_groups` and `ssOrder` against index `i−1`. OK.
- **≤ vs <.** The Prop. 3 claims and gap use closed ranges, as in the paper; the groups use open ranges, as in the paper. The cited bounds `n ≤ 5` and `n ≤ 4` match "at most five" and "at most four". `by_contra` on `6 ≤ n` correctly gives `n ≤ 5`. OK.
- **Missing constraints.** `g ∅ = 0` and `n ≥ 1` are present where needed. `Dominates` omits imputation membership, but this is harmless (see §1). OK.
- **Vacuous hypotheses.**
  - `0 ≤ t` is satisfiable.
  - The `IsTerminal` premise of `prop3_gap` is supplied by `prop3_claims`.
  - The `hQ`/`hτ` premises of `lemma3_general` hold for `Q = {A, B}` (`Sanity.genQ_pair`).
  - The `∀ k, IsTerminal g k → …` part of `constant_shift` would be vacuous for a non-terminating `g`. By DBH Lemma 3.2 no such game exists, and the `↔` part is unconditional.
  - The cited hypotheses: see the next item.
- **Cited theorems taken as hypotheses.** All three are labelled "cited" and appear only as explicit premises.
  - `CitedBiswas1999` (exact, `n ≤ 4` ⇒ large) matches Theorem 3 of Biswas et al. (1999), checked in the local copy `exact_games_p4_p5/refs_raw/dl/Biswas1999_KUN9812.txt`, l. 351–355.
  - `CitedEstevezFernandez2012` (stable ↔ large for `n ≤ 5`) matches the published abstract as recorded in `REFERENCES_CHECK.md`. I could not read the source locally. Only `→` is used, and `HasStableCore` includes a nonempty core, so a source convention that allows an empty stable core cannot make the Lean premise stronger than the source.
  - `CitedDietzenbacher2021` (large ⇒ `EgalitarianStable`) is Dietzenbacher's Theorem 3.5, "all large core games are PES stable", restated in Lean's terms. Dietzenbacher defines PES stability as "the procedural egalitarian solution lies in the core" (abstract; his footnote 2 identifies these games with DBH's egalitarian stable games). The Lean hypothesis is therefore Theorem 3.5 composed with DBH's equivalence (p. 184, `N ∈ Â` ⇔ solution in the core), which is not formalized. This is not a mismatch with the note: the note identifies the two notions explicitly (l. 59–63). But the README must state it.

## 5. README gap wording (proposed)

> Corollary 1 (six players is the minimum) and the five-player minimum for exact games
> (Section 2.3) are proved from three cited theorems that are taken as explicit,
> labelled hypotheses and are not formalized:
> - Estévez-Fernández (2012): with at most five players, a stable core is large.
> - Biswas et al. (1999, Theorem 3): an exact game with at most four players has a large core.
> - Dietzenbacher (2021, Theorem 3.5): every large-core game is PES stable.
>
> The last is stated for egalitarian stability as defined here (`N` is admissible in the
> terminal round). Its identification with Dietzenbacher's PES stability (the procedural
> egalitarian solution is a core allocation) rests on Dietzenbacher, Borm and Hendrickx (2017,
> p. 184), which is also not formalized, since the solution itself is not defined.
>
> Also not formalized:
> - DBH Lemma 3.2 (`A^{k-1} ⊆ A^k`, termination within `n` rounds);
> - DBH's identity `Â = {S : γ̂(S) = v(S)}`, and `γ̂ ∈ UC(v)` in general (only the instance for
>   `v` is checked);
> - Sharkey's "large ⇒ stable";
> - the statements of Shellshear and Sudhölter about `w`, beyond the relabelling arithmetic;
> - the six-player games of van Gellekom et al.;
> - the Python program.
>
> Lemma 4 is formalized in the restated form used in the proof of Theorem 1.
