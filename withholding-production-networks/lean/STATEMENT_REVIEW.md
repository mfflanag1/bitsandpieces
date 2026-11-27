# Model review of the Lean statements (`WithholdingNetworks/Skel`, namespace `Withholding.Skel`)

**This is a model review:** a hostile statement review by an AI model (Claude), 27 Nov 2026, not a
human referee report. No builds were run for it. Paper: the source version of
`../paper/manuscript.tex`; its line numbers are 3 higher than in `paper/manuscript.tex`.
Numbering: acmart shares one counter per section, so Thm 3.1 = `dim:main`, Prop 3.2 =
`dim:uniform-upper`, Prop 3.3 = `dim:finite-lower`, Prop 3.4 = `dim:out-upper`, Thm 4.1 =
`prod:upper`, Cor 4.2 = `prod:lp`, Thm 4.3 = `general:sqrt`, Prop 4.5 = `marginal:baseline`,
Thm 4.6 = `single:lower`, Lemma 4.7 = `lem:weighted-hierarchy`, Prop 5.1 = `floor:prop`.

**Verdict: YES-WITH-STATED-GAPS.** No definition or main statement mismatches the paper. One
real defect is in the *paper*: four Table 2 entries (and two sentences) are rounded up past the
certified values.

## 1. Definitions

| Lean | Paper | Verdict |
|---|---|---|
| `Forms`, `Fm`, `firstArgmin`, `Wsel` | `V` with priority order; `W` = first argmin of `Σ_i B_i w·b_i` (l. 787–815) | faithful (index order = priority; `Wsel` minimises `w·b_P`) |
| `capC` | `a_i = min{w·b_i, T}` | faithful |
| `wt`, `pq`, `mq`, `rq`, `zq`, `gq` | eqs. `prod:p`, `prod:hybrid`, `g` | faithful: `pq` sums over present sets `S ⊆ N∖{i}` with weight `q^{n-1-|S|}(1-q)^{|S|}` |
| `yForms`, `alphaJ`, `kappaJ` | eqs. `prod:payment`, `prod:constant` | faithful |
| `AdmissibleU`, `FactorU` | l. 780–784 (nonneg, coverage all `S`, nondecreasing in own bundle), eq. `funding` | faithful (`κ ≥ 1` not required; harmless) |
| `IsFd` | `𝔉_d` (l. 379–382) | faithful; `F(0)=0` follows from `homog` with `c>0` |
| `UG` | `U_i = F(C) − F(C−b_i)` | faithful |
| `AdmissibleS`, `FactorS`, `leoS` | single-resource domain, Leontief with `k` resources × `m` owners | faithful |
| `Aval`, `Zsum`, `ph`, `Tcal` | `A, Z, p_h, 𝒯` (l. 1118–1127) | faithful |
| `IsFlowOn`, `flowVal`, `maxFlow` (`sSup`) | max flow through the coalition's edges | faithful (set nonempty and bounded by capacities on a finite graph) |
| `IsStructuralCut`, `numCuts` | inclusion-minimal source–sink edge cuts (l. 913–916) | faithful |
| `MV`, `ME`, `DV`, `DE`, `dtl`, `dhd`, `dsrc`, `dsnk`, `dagProf` | module and series composition, reports 1/m and m² (l. 2043–2053) | faithful |
| `WOwner`, `InUnit`, `WPAdm` | Lemma B.1 institution, `r = n+2`, unit intervals; eq. `wp` for every coalition | faithful (`b−δ` stays in the domain) |
| `hW` | `h(x) = x(2 − e^{−1/x})` | faithful |
| `certOK`, `headN` | Table 2 certificate arithmetic | sound only through `cert_sound` (proved); uses `e^{-1} ≤ 0.36788` and `(1−x)^k ≤ e^{−kx}` |

No ℚ/ℝ, `Fin` or `≤`/`<` traps found: everything is over ℝ; `Fin (n+2)` gives `d = n+2` and the
conclusion `1 + c(n+1) = 1 + c(d−1)`.

## 2. Main theorems

| Paper | Lean | Verdict |
|---|---|---|
| Thm 4.1 (rule) | `thm41_rule`: `yForms` admissible, factor `κ_j(K)`, zero at `T=0`, pays `w·b_i` at `K=1` | FAITHFUL (finite part) |
| Thm 4.1 | `thm41`: same for every `Tech` with `K = |V|` | WEAKER: asymptotic sentence `(1+o(1)) log K/log log K` omitted; "factor one at K=1" is implied |
| Prop 4.5 | `prop45_Fd` (+ `prop45_minLinear`, `minLinear_mem_Fd`) | FAITHFUL for all `F ∈ 𝔉_d`; WP for `0 ≤ δ ≤ b_i` as in Def. 2.1 |
| Prop F.1(a) | `propF1a_Fd` | FAITHFUL (superadditivity derived) |
| Lemma 4.7 | `weighted_hierarchy` | FAITHFUL |
| Table 2 lower column | `table2_K_small`, `table2_K1e3` … `table2_K1e100` | WEAKER: statement about the Leontief institution with `k ≤ K` resources; the step to `β^prod(K)` (Obs. 2.3, monotonicity in K) is not formalised; values are 1.3152, 1.3152, 1.9684, 2.2954, 2.9931, 4.6556, 8.3305, 14.6618 (see §3b) |
| App. E (`dag:transport`, `dag:mean`) | `dag_lower_bound` | FAITHFUL (`E T` replaced by its closed form `𝒯`) |
| App. E (`dag:value`) | `dag_value` (requires every type `< m`) | FAITHFUL on the paper's range (`h ≤ d_0 < m`) |
| App. E (simple DAG) | `dag_simple_acyclic` | FAITHFUL |
| App. E (`K = kχ_{m,R}`, `1 ≤ χ ≤ 2^{2R+2m}`) | `dag_cut_count` with `0 < m`, `0 < R` | FAITHFUL (see §3a) |
| Thm 3.1, `c` | `thm31_c` | FAITHFUL |
| Thm 3.1, `D_d^WP ≥ 1+c(d−1)` | `thm31_wp_lower`, `thm31_wp_finite` | WEAKER: the finite-institution contrapositive the proof uses (l. 1741–1752), `d ≥ 2`; `D_d^WP` (sup of infima) is not defined in Lean, the one-line infimum step is not formalised; Lemmas B.1–B.3 not formalised as stated (different proof) |

## 3. Specific checks

**(a) `0 < m`, `0 < R` on `numCuts_series` / `dag_cut_count`.** Correct and matches the paper.
App. E fixes `d_0 ≥ 1`, `m > d_0`, `R ≥ 1` (l. 2043), so `m ≥ 2`, `R ≥ 1`; the final choice is
`R = m`. Without them the claim is false: with `m = 0` or `R = 0` a module has no
source–sink path, the empty set is the only structural cut, so `numCuts = 1 ≠ k` for `k ≥ 2`.
The Lean hypothesis (`m ≥ 1`) is weaker than the paper's (`m ≥ 2`), so nothing is lost.

**(b) Table 2 values.** Lean certifies exactly the 4-decimal floors 1.3152 (`K = 10^3, 10^4`),
1.9684 (`10^6`), 2.2954 (`10^9`), 2.9931 (`10^12`), 4.6556 (`10^24`), 8.3305 (`10^50`),
14.6618 (`10^100`), and 1 for `K = 2, 10, 100`. The Lean `(d_0, k)` agree with the supplement
(`outputs/finite_K_values.json`: h = 2, 4, 5, 7, 12, 23, 42; k = 580, 963268, …). The
supplement's lemma values are 1.315511, 1.968453, 2.295494, 2.993111, 4.655607, 8.330599,
14.661807. So the paper's printed **1.32, 1.97, 2.30, 4.66 exceed both what Lean certifies and
what the paper's own program computes**; 2.99, 8.33, 14.66 are fine. The same overstatement
appears at l. 174 ("1.32 at K=10^3, 1.97 at K=10^6") and l. 938 ("certified … lower bound is
1.97"). Also l. 2254–2255 print 1.9685 and 2.2955, which are rounded up from 1.968453 and
2.295494 (1.3155 is fine). Paper fix: print floors (1.31, 1.31, 1.96, 2.29, 2.99, 4.65, 8.33,
14.66; in the appendix 1.9684, 2.2954), or say "rounded to nearest". This is a paper fix, not a
Lean issue; the Lean statements are correct.

**(c) WP lower bound hypothesis.** `thm31_wp_lower` assumes `∀ n0, ∃ y, WPAdm y κ` with one κ.
`Sanity.sanity_wp_rule` only gives factor `(n+2)·n0`, which grows with `n0`, so in Lean the
hypothesis is not shown satisfiable for any κ, and an unsatisfiable hypothesis would make the
theorem vacuous. It is **not vacuous**: the proportional rule
`y_o(b) = T·b_o / C_{j(o)}` (0 if `C_{j(o)} = 0`), `T = min_j C_j`, is in `WPAdm` with
`κ = n+2 = d` for every `n0`. Proof sketch: budget `Σ_o y_o ≤ dT`; coverage via the term of a
resource `j*` with `C_{j*} = T`, which equals `b_{S,j*} ≥ F(b_S)`; WP: each resource term
`T b_{S,j}/C_j − T'(b_{S,j}−δ_j)/(C_j−δ_j)` is `≥ 0` (since `T' ≤ T` and `(a−x)/(c−x) ≤ a/c`), and
the `j*` term is `≥ min_j δ_j = F(δ_S)` because `T' ≤ T − min_j δ_j` and
`δ_{j*}(T − b_{S,j*}) ≥ x(T − b_{S,j*})`. An exact-rational random test (20,000 instances, r ≤ 4,
n0 ≤ 4; script `wp_prop.py`, not included) found no violation. So the theorem
has real content (it then gives `1 + c(d−1) ≤ d`); a Lean `sanity_wp_uniform` with this rule
would close the point. Tightness, `κ = 1+c(d−1)`, is the paper's Prop 3.4 (`dim:out-upper`)
with Obs. 2.3. The Skel `STATEMENTS.md` note 7 and the `Sanity.lean` docstring call it
"Prop 3.6"; with the paper's numbering it is **Prop 3.4**. (Both labels are corrected in this copy.)

## 4. Skeleton writer's notes (STATEMENTS.md)

1. Thm 4.1 finite only: agreed; the asymptotic sentence is a pure limit claim. Exact-rational
   remark omitted: fine.
2. Prop 4.5 via Jensen instead of supporting prices: statement unaffected. Agreed.
3. F.1(a): agreed.
4. Configuration average instead of symmetrisation: proof device only; statements of Lemma 4.7
   and App. E unchanged. Agreed.
5. Table 2: agreed and confirmed (§3b); the paper should be fixed. The `β^prod` link is a stated gap.
6. App. E scope: agreed. Cor. 4.2 and Prop. E.1 not formalised.
7. WP lower bound: agreed it is the theorem's finite content; see §3c on satisfiability and the
   label (3.4, not 3.6).
8. Ranges: agreed; `k ≥ 2` unused is harmless.
9. Not formalised (Thm 4.6, padding, Obs. 2.3): agreed.
10. Evidence: superseded by kernel-checked proofs per the brief.

## 5. What the new Lean adds over the staged `withholding-production-networks/lean/`

The staged folder has `FiniteObstruction.lean` (Prop 3.3, DP lower half of Thm 3.1),
`CoreEnvelope.lean` (Prop 5.1 on the paper's instance) and `GrandMarginal.lean` (Prop 4.5 for
min-linear F; F.1(a) with superadditivity as hypothesis); they are byte-identical to the copies
here. Its `STATEMENTS.md` lists as not formalised: Thm 4.1, Lemma 4.7 and Table 2, App. E, and
the WP lower bound. The Skel adds all four, plus Prop 4.5 and F.1(a) for all of `𝔉_d` and the
existence and uniqueness of `c`. Note: the staged `README.md` says "No Lean formalization",
which is already wrong for the old files and must be replaced.

## 6. README gap wording (whole withholding Lean)

> **Lean.** Formalised (Lean 4.32.1 + Mathlib, no `sorry`, standard axioms): Prop 3.3 and
> `D_d^DP ≥ (d+1)/2`; `D_d^WP ≥ 1+c(d−1)` for `d ≥ 2`, in the finite form the proof uses (for
> each `κ < 1+c(d−1)` some Leontief institution with unit report intervals has no rule with
> factor κ), by a different, elementary proof (Lemmas B.1–B.3 are not formalised); existence and
> uniqueness of `c`; Theorem 4.1 apart from its asymptotic sentence; Prop 4.5 for every
> `F ∈ 𝔉_d` (the bound `KT` for min-linear F); Prop 5.1 on the paper's instance with scalar
> reports; Prop F.1(a); Lemma 4.7; App. E's finite bound, value formula, simple acyclic graph
> and cut count `K = kχ_{m,R}` (`m, R ≥ 1`); and Table 2's lower column as bounds for the
> Leontief institution with `k ≤ K` resources. Lean certifies 1.3152, 1.9684, 2.2954, 2.9931,
> 4.6556, 8.3305 and 14.6618; the printed 1.32, 1.97, 2.30 and 4.66 are rounded up and are not
> certified. Not formalised: the upper bounds of Thm 3.1 (Props 3.2, 3.4), Cor 4.2, Thm 4.3,
> Thm 4.6 and every asymptotic statement, Prop E.1, Prop F.1(b), Observation 2.3 (the step from
> one institution to `β^prod(K)` or `D_d`), and the case `d = 1`. The WP hypothesis (one κ for
> every number of owners) is not shown satisfiable in Lean; it holds at `κ = d` by a
> proportional rule, checked by hand.

(If the paper's Table 2 is corrected to floors, replace the sentence on 1.32/1.97/2.30/4.66
with "Lean certifies every printed value".)
