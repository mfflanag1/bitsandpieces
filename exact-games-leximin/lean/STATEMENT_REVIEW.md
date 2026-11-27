# Statement review (model review): exact-games Lean, 27 Nov 2026

**This is a model review.** It was written by an AI model (Claude), acting as an adversarial
statement reviewer. It is not a human referee report.

Paper: `paper/manuscript.tex` (line numbers below refer to that file). Lean:
`ExactGamesLeximin/ExactGames/Skel/{Defs,Main,Sanity}.lean` plus the reused `Basic`, `Staged`,
`Rational` definitions. The review compares statements only. No builds were run for it, and
proofs and axioms were out of its scope; the build and axiom audit are in `BUILD_AND_AXIOMS.txt`.

**Verdict: YES-WITH-STATED-GAPS.** No definition or main statement mismatches the paper. The
gaps are partial coverage (Theorem 2.4 pair (2,3)), packaging (the "only if" directions as stated
assume integrality and, for 2.4, indecomposability), one cited theorem taken as a hypothesis
(Theorem 2.2, Lorenz half), and the existence of `Lmin` taken as a hypothesis.

## 1. Definitions

| Lean | Paper | Assessment |
|---|---|---|
| `Core` (`∀ S`, includes `∅`) | l. 190–192 | faithful |
| `Tight`, `slack` | l. 193–195 | faithful |
| `IsExact` (nonempty `S`) | l. 195–196 ("coalition" = nonempty, l. 186) | faithful |
| `ZeroNormalized` | l. 196 | faithful |
| `Decomposable` (`N1`, `N1ᶜ` nonempty, additive for all `S`) | l. 199–202 | faithful, but see trap T1 |
| `IsCut` (nonempty, `H = Lᶜ`, strict `<`) | l. 212–216 | faithful |
| `ExactPartition`, `IsEPGame` | Def. 2.1 (l. 219–223) | faithful |
| `theta` (mergeSort, nondecreasing), `IsLmin` (`ψ ∈ Core`, every other core `x` has `θ x < θ ψ` in `List` lex order) | l. 206–210 | faithful; existence of `Lmin` is not built in (it is a hypothesis wherever used) |
| `topSum`, `LorenzDominates` (equal totals, all `k`, one strict) | l. 225–227 | faithful (`k ∈ ℕ`; `k = 0` and `k ≥ n` add only equalities) |
| `LlerenaMauriLorenz` | Thm 2.2 (l. 229–233), Lorenz half | matches the paper's statement of the cited theorem; quantifies over games with `v ∅ = 0` and `x ∈ Core v` (so balanced). The Dutta–Ray half is omitted. I did not re-read the original 2017 article; the wording matches the manuscript's citation |
| `InTangent` | tangent cone `𝒟` (l. 477–480) | faithful (`T = ∅` adds only `0 ≤ 0`) |
| `load` | loads in §§4–5 | faithful |
| `SplitHyp` | §2 standing assumption + §7 setup + tight split (l. 253–262, 1026–1030) | faithful |
| `nuPair`, `InDL`, `extL` | `⟨ν^T,d⟩`, `𝒟_L`, extension (l. 1053–1074) | faithful |
| `mmin` | (`eq:staircase`) | faithful for `h ≥ 1` (`mmin 0 = 2` is never used: every use assumes `1 ≤ h`) |
| `envOf` | Lemma 3.1 envelope | faithful; duplicated generators do not change the min |
| `F1.*` | Prop. 6.1 (l. 868–874) | checked term by term, incl. the `4 < m` guard on `(m-4)e₅` (index 4 = `r` when `m = 4`) |
| `F2.*` | Prop. 6.2 (l. 906–916) | checked term by term (`ρ = h-2`, `D = ρ(ρ-1)`, `u, z, w^κ, φ, q^j`, index layout) |
| `F3.*` | Prop. 6.3 (l. 963–974) | checked term by term (`r₁ = m`, `r_h = m+h-1`) |
| `FA.*` | Prop. 7.5 (l. 1163–1177) | checked; `FA.oth` is one admissible choice of the paper's unspecified "other coordinate" |
| `FB.*` | Prop. 7.6 (l. 1207–1215) | checked term by term |
| `SlackCutRealized`, `TightSplitRealized` | Thm 2.4 / 2.5 existence | include `IntegerValued` (both) and `¬Decomposable` (2.4). Do not include `v ∅ = 0` (trap T1) |

## 2. Main theorems (`ExactGames.Skel.Main`)

| Paper | Lean | Verdict |
|---|---|---|
| Lemma 2.3 (1st) | `lemma_2_3`: `hLM`, `v ∅ = 0`, `x ∈ Core`, EP ⇒ `IsLmin v x` | FAITHFUL, conditional on Thm 2.2 (hypothesis) |
| Lemma 2.3 (2nd) | `lemma_2_3_iff`: given `IsLmin v ψ`, `IsEPGame v ↔ ExactPartition v ψ` | FAITHFUL, conditional on Thm 2.2; `Lmin` existence assumed |
| Lemma 2.3 consequence | `not_ep_of_slack_cut` | FAITHFUL (conditional on Thm 2.2) |
| Cor. 2.6, 5 players | `cor_2_6_five`: `ex27`, `fam1m4` exact, zero-normalized, not EP | FAITHFUL, conditional on Thm 2.2 |
| Cor. 2.6, `n ≤ 4` | `cor_2_6_small`: every cut of `ψ` tight, for any `ψ` with `IsLmin` | FAITHFUL for the cut claim; WEAKER in that `Lmin` existence is a hypothesis |
| Cor. 2.6, `n ≤ 4`, rest | `cor_2_6_small_lorenz`: EP game + Lorenz domination | conditional on Thm 2.2; Dutta–Ray clause NOT stated (WEAKER) |
| Lemma 4.1 | `lemma_4_1` | FAITHFUL (STRONGER: no exactness/zero-normalization) |
| Cor. 4.4 | `cor_4_4` | FAITHFUL (STRONGER: no zero-normalization) |
| Lemma 5.1 | `lemma_5_1` | FAITHFUL (STRONGER: `φ ∈ Core`, not `Lmin`; cut replaced by `r ∉ L`, `insert r L = univ`) |
| Prop. 5.2 | `prop_5_2` | FAITHFUL |
| Lemma 5.3 | `lemma_5_3` | FAITHFUL (STRONGER: "proper" and `H ≠ N` dropped) |
| Prop. 5.5 | `prop_5_5_h2`: `|L| = 2` slack ⇒ `|H| ≠ 2` | WEAKER: `|H| = 2` only; `|H| = 3` missing (`|H| = 1` follows from Prop. 5.2) |
| Prop. 6.1 | `prop_6_1`, `realized_6_1` (all `m ≥ 4`) | FAITHFUL |
| Prop. 6.2 | `prop_6_2`, `realized_6_2` (all `m ≥ 2, h ≥ 4`) | FAITHFUL |
| Prop. 6.3 | `prop_6_3`, `realized_6_3` (all `m ≥ 3, h ≥ 2`) | FAITHFUL ("two payoff levels" readable off `F3.psi`, not stated) |
| Thm 2.4 "if" | `theorem_2_4_if` | FAITHFUL incl. "integer-valued and indecomposable" (see T1) |
| Thm 2.4 "only if" | `theorem_2_4_only_if` | WEAKER: excludes `(m,h) = (2,3)`; hypothesis `SlackCutRealized` restricts to integer-valued indecomposable games (the general lemmas `cor_4_4`, `prop_5_2`, `prop_5_5_h2` have no such restriction) |
| Thm 2.4 iff | `theorem_2_4` | WEAKER, as above |
| Lemma 7.3 (i)–(iv) | `lemma_7_3` | FAITHFUL (`T = ∅` cannot satisfy the strict inequality of (ii)) |
| Prop. 7.4 | `prop_7_4` | FAITHFUL |
| Prop. 7.5 | `prop_7_5`, `split_realized_A` (all `p, q ≥ 2`) | FAITHFUL |
| Prop. 7.6 | `prop_7_6`, `split_realized_B`, `split_realized_B'` (all `q ≥ 3` + mirror) | FAITHFUL |
| Thm 2.5 "only if" | `theorem_2_5_only_if` | WEAKER: hypothesis includes `IntegerValued`, which the paper's Thm 2.5 does not have. The general necessity is in the lemmas (`split_pq1` L38, `prop_7_4` on `SplitHyp`) but is not a Main statement |
| Thm 2.5 iff | `theorem_2_5` | "if": STRONGER (integer-valued). iff as stated: WEAKER only through integrality on the "only if" side |
| (helper) | `mmin_of_ge4` | trivial helper |

## 3. Statement writer's concerns (`STATEMENTS.md`, faithfulness notes)

1. **Thm 2.2 as hypothesis.** Agreed: it is the paper's Lorenz statement, stated literally and
   clearly labelled. It cannot be instantiated in Lean, so `lemma_2_3`, `lemma_2_3_iff`,
   `not_ep_of_slack_cut`, `cor_2_6_five` and `cor_2_6_small_lorenz` are only as good as the cited
   theorem. Strictness is consistent: by convexity of the core, no other core allocation has the
   same `θ` as `Lmin`. Original article wording not re-checked (web search found only abstracts).
2. **Families.** Agreed. I re-checked every generator against the paper. `Sanity` ties the
   corners to the old kernel-checked instances. `FA.oth` is a legitimate choice.
3. **Packaging.** Agreed that the "only if" directions are formally weaker. Add trap T1 below.
4. **Strengthenings.** Agreed; all drop hypotheses only.
5. **Changed proofs.** Statements unaffected; not a statement issue.
6. **Lemma 7.3.** Agreed.
7. **Lemma 4.1.** Agreed; `InTangent` is the paper's `𝒟`.
8. **Truth checks.** Superseded now that the lemmas are proved.

## 4. Traps

- **T1 (packaging, minor).** `SlackCutRealized` does not require `v ∅ = 0`. If `v ∅ ≠ 0`, then
  `Decomposable v` is false (take `S = ∅`: `v ∅ = 2 v ∅`), so `¬Decomposable` would be free. The
  certified witnesses are `envOf` games, where `v ∅ = inf'` of empty sums `= 0` by definition, and
  `prop_6_1..3` name them explicitly. So `theorem_2_4_if` is faithful after unfolding, but the
  proposition `SlackCutRealized m h` alone does not certify indecomposability in the paper's
  sense. The same applies to the old `realized_*` instances (there `v ∅ = 0` is checked in
  `cor_2_6_five`). Suggested fix (optional): add `v ∅ = 0` to the definition, or state
  `F.game … ∅ = 0` beside each family.
- ℚ vs ℝ: families are over ℝ directly. The old examples are over ℚ, cast to ℝ, and `Sanity`
  equates the two. OK.
- Fin off-by-one: checked all index layouts (F1 `4 < m` guard; F3 `r_h = m+h-1`; FA `y₁ = p`,
  `A₄` for `p+1 ≤ j < p+q`; FB `y = [1, q]`). OK.
- ≤ vs <: cut strict, slack strict, Lorenz `≤` + one strict, `4 ≤ |L|`, `2 ≤ |L|`, `4 ≤ p+q`,
  `2 ≤ |Q∖T|`, `mmin h ≤ m`: all match.
- Missing constraints: the paper's `n ≥ 2` and `v(∅) = 0` are absent from `IsExact`/`Core`. For
  necessity results this only strengthens them. For existence see T1.
- Vacuous hypotheses: `SplitHyp` is inhabited (`Sanity.splitHyp_famA22`, `splitHyp_famB3`).
  `IsLmin` is inhabited by every family. `LlerenaMauriLorenz` is the one uninstantiable
  hypothesis (cited theorem).
- Cited theorems as hypotheses: only Thm 2.2 (Lorenz half), named `LlerenaMauriLorenz` and
  documented.

## 5. What the new Lean adds over the earlier certified files

Earlier (`ExactGames/{Basic,Staged,Rational,Examples,Appendix}.lean`, 31 results): Lemmas 3.1–3.3, 7.2; Prop. 7.1 (the `q = 0` case);
A.2(i), A.3, A.4; Example 2.7; Example A.5; instances only of Props 6.1–6.3 at the four staircase
corners and of Props 7.5/7.6 at `(2,2)`, `(1,3)`, `(3,1)`; Cor. 2.6 five-player part without the
Lemma 2.3 step. No impossibility results.

New (Skel): every family for all parameters (Props 6.1–6.3, 7.5, 7.6, incl. indecomposability);
Thm 2.4 "if" for all pairs; Thm 2.4 "only if" for all pairs except `(2,3)`; Thm 2.5 complete;
Lemma 4.1, Cor. 4.4, Lemma 5.1, Prop. 5.2, Lemma 5.3, Prop. 5.5 for `|H| = 2`, Lemma 7.3,
Prop. 7.4; Cor. 2.6 `n ≤ 4` (every cut tight); Lemma 2.3 and Cor. 2.6 (five players) conditional
on Thm 2.2.

Note: the README's earlier line "No Lean formalization" was out of date; it has been replaced.

## 6. README gap wording (whole exact-games Lean, old + new)

Suggested README wording:

> **Lean (Lean 4 + Mathlib; no `sorry`, standard axioms only).** Formalized for all parameters:
> Propositions 6.1–6.3, 7.5 and 7.6 (the realizing families, including integrality and, for
> Section 6, indecomposability); Theorem 2.4 "if" for every pair; Theorem 2.5 in full;
> Lemmas 3.1–3.3, 4.1, 5.1, 5.3, 7.2, 7.3; Corollary 4.4; Propositions 5.2, 7.1, 7.4;
> Example 2.7; Example A.5; Lemma A.2(i) and Propositions A.3–A.4.
> **Gaps.** (1) Theorem 2.4 "only if" is proved for every pair except `(m,h) = (2,3)`: Proposition
> 5.5 is formalized only for `|H| = 2`. Lemma 4.2, Theorem 4.3, Proposition 4.5, Corollary 4.6
> and Lemma 5.4 are not formalized (Mathlib has no finite Farkas lemma). (2) As stated in Lean,
> the "only if" directions of Theorems 2.4 and 2.5 assume the game is integer-valued (and, for
> 2.4, indecomposable). The underlying lemmas hold for all zero-normalized exact games.
> (3) Theorem 2.2 (Llerena–Mauri) is not proved. Its Lorenz half is an explicit hypothesis of
> Lemma 2.3 and of Corollary 2.6's "not an exact partition game" and Lorenz clauses. The
> Dutta–Ray clause of Corollary 2.6 is not stated. (4) The existence of the leximin core
> allocation is assumed, not proved. (5) Not formalized: Lemma A.2(ii) and the introduction's
> large-core vertex enumerations. (6) Lean's game type does not fix `v(∅) = 0`. The realizing
> games are lower envelopes, where `v(∅) = 0` holds by definition.
