# Lean statements: withholding-production-networks

Lean 4.32.1 with Mathlib (tag v4.32.1). Three files in `WithholdingNetworks/`, built as modules of the library `WithholdingNetworks`:
`FiniteObstruction.lean`, `CoreEnvelope.lean`, `GrandMarginal.lean`. `BUILD_AND_AXIOMS.txt`
has the build result and the axiom report. There is no `sorry`, `admit`, `native_decide` or
new axiom. Every `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

Statement numbers refer to the merged manuscript (P8+P9 flagship). They are given by name as
well, because numbering can change.

The coalition-size companion's 11/10 Fano certificate (`FanoK3.lean`) is a separate result
and is not repeated here.

## 1. `FiniteObstruction.lean`: Proposition 3.3 ("A finite obstruction") and the lower half of Theorem 3.1 for destruction-proofness

### Objects

| Lean | Mathematics |
|---|---|
| `Owner m t = (Fin m × Fin t) ⊕ Unit` | `m t + 1` owners. `inl (g,k)` is the k-th owner of group g; `inr ()` is the owner of the last resource. With `m = d − 1`, this gives `(d−1)t + 1` owners. |
| `Res m = Option (Fin m)` | `d = m + 1` resources: `some g` for the group resources, `none` for resource d. |
| `leontief x` | `F(x) = min_r x_r`. |
| `agg b S` | the coalition aggregate `b_S`. |
| `InBox b` | every report lies in the unit box `[0,1]^d`. |
| `Admissible y κ` | `y` is nonnegative, covers every coalition (eq. coverage), has factor κ (eq. funding), and is destruction-proof for every coalition (eq. dp with s = ∞: withdrawals `0 ≤ δ ≤ b` supported on S). All conditions are imposed on unit-box profiles only. |

### Results

| Lean | Paper | Notes |
|---|---|---|
| `avg_admissible`, `avg_invariant` | the first step of the proof: average the rule over all permutations of owners and of resources | **Proved, not assumed.** The averaged rule satisfies the same conditions with the same κ, and it is invariant under every relabelling. |
| `finite_obstruction` | **Prop. 3.3**: `κ ≥ 1 + (t−1)((d−1)t−1)/(2t²+(d−3)t−1)` for `d ≥ 2`, `t ≥ 2` | Stated with `d = n + 2`, so `d−1 = n+1` and `d−3 = n−1`. No symmetry, continuity or other structure is assumed of `y`. |
| `finite_obstruction_d2` | remark after Prop. 3.3: for d = 2 the same profiles give `1 + (t−1)/(2t)` | `n = 0`. |
| `three_owners_five_quarters` | the same remark: `5/4` with three owners | `d = 2`, `t = 2`. |
| `dp_frontier_lower` | lower half of **Thm. 3.1**, destruction-proof part: `D_d^DP ≥ (d+1)/2` | Hypothesis: factor κ is achievable on the Prop. 3.3 instance for every t ≥ 2. |

**How the proof differs from the paper.** The bound and the three profiles P0, P1 and P2 are the paper's. The paper uses the full symmetry of the averaged rule. The Lean proof uses fewer symmetries:
- **At P0.** It sums the coverage inequality over the t transversals instead of using equal payments within groups. Only the swap of resource d−1 with resource d (together with the matching owners) is used.
- **At P1.** The swaps of group 0 with group g are used.
- **At P2.** It sums the pair coverage inequalities instead of using equal payments.

### Not formalised
- The upper half of Thm. 3.1: the integral rules of Props. 3.2 and 3.4.
- The withholding-proof lower bound (App. B). It needs compactness, price reduction and a differential inequality.
- The case d = 1.

## 2. `CoreEnvelope.lean`: Proposition 5.1 ("Monotone envelope of a core selection")

### Objects

| Lean | Mathematics |
|---|---|
| `Ow g = Fin g × Fin 2` | owners `h_j = (j,0)` and `l_j = (j,1)` of pool j. Each owner holds its own resource, so `n = d = 2g`. |
| `Prof g` | scalar own-resource reports (the single-resource domain). |
| `worth hg b S` | `F(b_S) = min_j (b_S,h_j + b_S,l_j)`, a min-linear technology with g forms and 0/1 coefficients. |
| `IsCoreSelection hg q` | at every nonnegative profile, `q_N = F(C)` and `q_S ≥ F(b_S)` for all S. |
| `SingleDP y` | lowering one's own report does not raise one's own payment. |
| `Pi1 j`, `Pi2 i j` | the profiles Π_j and Π_ij of the proof. `Pi2_update` shows that Π_ij is Π_j with h_i lowering its report from 4 to 1. |
| `envelope q b o` | `E^q_o(b) = sup_{0 ≤ a ≤ b_o} q_o(a, b_{−o})`, written as `sSup`. |

### Results

| Lean | Paper | Notes |
|---|---|---|
| `core_Pi1` | proof of (b): at Π_j the two owners of pool j each receive at least 1 | |
| `core_Pi2` | proof of (b): at Π_ij, `q_{h_i} + q_{h_j} ≥ 1` | The paper derives equality; the inequality is all that is needed. |
| `envelope_ge`, `envelope_dp`, `envelope_least` | **Prop. 5.1(a)** in this model | `E^q` is finite (bounded above), dominates q, is destruction-proof for single owners, and lies below every such y ≥ q. |
| `envelope_bound` | the "Consequently" sentence of **Prop. 5.1**: every y ≥ q that is destruction-proof for single owners has some Π_j with `F(C) = 2` and `y_N ≥ (g+3)/4 · F(C) = (n+6)/8 · F(C)` | For every g ≥ 2. |
| `envelope_of_core_selection` | **Prop. 5.1(b)** as stated, for `E^q` | |

**Weakening.**
- **Domain.** The paper takes the unbounded domain. Here reports are scalars in the owner's own resource. Every hypothesis is used only at such profiles, so the theorem applies to the restriction of any rule on the unbounded domain (Observation 2.3).
- **Part (a).** It is formalised for this technology only, not for every min-linear F.

## 3. `GrandMarginal.lean`: Proposition 4.5 ("Grand-marginal rule") and Proposition F.1(a)

### Objects

| Lean | Mathematics |
|---|---|
| `Tech d` | a min-linear technology: a finite nonempty family V of nonnegative vectors, with `K = |V|`. |
| `F τ x` | `min_{w∈V} w·x`. |
| `U τ b i` | `U_i = F(C) − F(C − b_i)`. Owners form any finite type ι, with n = `Fintype.card ι`. |

### Results

| Lean | Paper | Notes |
|---|---|---|
| `U_nonneg`, `U_dp` | Prop. 4.5: U is nonnegative and destruction-proof for single owners | |
| `U_withholding` | Prop. 4.5: U is withholding-proof for single owners | Proved for every δ, not only for `0 ≤ δ ≤ b_i`. |
| `U_cover` | Prop. 4.5: U covers every coalition | Uses a minimising form at C. |
| `U_budget_owners`, `U_budget_dim`, `U_budget_forms`, `U_budget` | Prop. 4.5: `U_N ≤ min{d, n, K}·F(C)` | `U_budget_dim` uses `ρ_i = Σ_{e: C_e>0} b_ie/C_e` in place of the paper's maximum; the bound is the same. |
| `F_superadd`, `F_smul`, `F_mono` | eq. (superadditive), homogeneity and monotonicity for min-linear F | |
| `shapley_admissible` | **Prop. F.1(a)**: for two owners, the Shapley payments sum to `F(b_1+b_2)`, are nonnegative, cover both singletons and are monotone in the owner's own bundle | Stated for any technology that is monotone, nonnegative and superadditive on the orthant. |
| `shapley_admissible_minLinear` | Prop. F.1(a) for min-linear F | The hypotheses are discharged. |

**Weakening.**
- **Prop. 4.5.** The paper proves the d-bound, the n-bound and coverage for every F in 𝔉_d. Here they are formalised for min-linear F only. The general case needs supporting prices on faces of the orthant.
- **Prop. F.1(a).** Superadditivity of a general F in 𝔉_d (from concavity and homogeneity) is a hypothesis, not derived. Coverage of the empty coalition also needs F(0) = 0, which holds in 𝔉_d.

## Not formalised in this paper, and why

| Item | Why not |
|---|---|
| Thm. 4.1 (forms rule, `log K / log log K`), Thm. 4.3, Cor. 4.2 | probabilistic rule, integrals over q, LP duality |
| Lemma 4.7 (weighted-profile hierarchy) and Table 2's certified lower bounds | Exact and finite, but each certificate has hundreds to millions of resources, with Poisson-weighted averaging over profiles; well beyond a day |
| App. E (DAG lower bound), Prop. E.1 (subdivision) | needs max-flow/min-cut; the cut counts are not computed |
| Worked example and Prop. F.1(b) | numerical illustrations, already checked in exact rationals by the supplement |
| Asymptotic rates | out of scope |

**The d = 2 graph bound.** The graph results (the `1 + 1/√2` path rule, and the graph 3/2 bound) were cut from this manuscript. In the flagship, the d = 2 finite bound is the d = 2 case of Prop. 3.3, which is formalised above (`finite_obstruction_d2`, limit 3/2 via `dp_frontier_lower`).
