# Hostile statement review: TreeCycle pilot (18 main theorems)

Reviewer scope: do the Lean definitions and the 18 statements in `TreeCycle/Pilot/Main.lean`
say what `tree_cycle_p1_p7_anor/manuscript.tex` says? Proofs not reviewed. As a side check,
`#print axioms` on all 18 (via `lake env lean` on a scratch file) gives
`[propext, Classical.choice, Quot.sound]` for every one, so no `sorryAx` (the docstring in
`Main.lean` saying the lemmas "may still be `sorry`" is out of date).

**Verdict: YES-WITH-STATED-GAPS.** No mismatches. Two statements are weaker than the paper
(B.1(a), leximin existence), one paper result is only half there (Prop. simplex, and it is not
a main theorem), and everything is stated over ℚ.

## 1. Definitions

| Object | Paper | Lean | Verdict |
|---|---|---|---|
| Market | graph G, nonneg real matrices A_uv | `Market J` = three ℚ matrices A=A₁₂, B=A₁₃, C=A₂₃ (triangle only, no nonnegativity field); `PathMarket n J` = path with K=n+2, ℚ matrices, `nonneg` field | Faithful for the triangle and the path. ℚ, not ℝ |
| Team, worth | t ∈ J^V, w(t)=Σ A_uv(t_u,t_v) | `Team J = J×J×J`, `worth = A t₁ t₂ + B t₁ t₃ + C t₂ t₃`; `PathMarket.worth = Σ_s A_s(t_s,t_{s+1})` | Faithful |
| Matching, v(S) | pairwise disjoint teams; v(S) = max w(P), P inside S, empty matching 0 | `IsMatching`: distinct teams differ in every sector; `v` = `sup'` over `matchingsIn S` (includes ∅) | Faithful |
| Core | {p ∈ ℝ^N : p(N)=T, p(S) ≥ v(S) ∀S} | `{p : Player J → ℚ | Σp = v univ ∧ ∀ S, v S ≤ Σ_S p}` | Faithful up to ℚ. No missing constraint (nonnegativity follows from singletons, `mem_core_iff`) |
| Core maximum | H_i = max{p_i : p ∈ core} | `IsCoreMax M i h`: ∃ p ∈ core with p i = h, and ∀ p ∈ core, p i ≤ h | Faithful (attained max) up to ℚ |
| θ-protected, ρ | p_i ≥ θH_i; ρ = max θ | `Protected H θ p : ∀ i, θ * H i ≤ p i`; ρ stated as witness + upper bound | Faithful |
| Leximin | point of core whose sorted vector is lex-largest, all Km coordinates | `IsLeximin K x`: x ∈ K and every y ≠ x in K has strictly lex-smaller sorted vector (every enumeration) | Faithful as a predicate (uniqueness built in). Existence not proved |
| M_q | Table tab:entries, J = {L₀}∪{O_s,L_s,R_s} | `Lab q = Fin(q+1) ⊕ Fin q ⊕ Fin q`; `O k`,`R k` = O_{k+1},R_{k+1}; `triA/B/C` | Faithful. Checked entry by entry: A(O_s,O_s), A(O_s,R_s), B(O_s,O_s), B(O_s,L_s) via `s = k.succ`, C(L_s,L_s), C(R_s,R_s), C(R_s,L_s) via `k.succ`, C(L_{s-1},O_s) via `k.castSucc`. No off-by-one. `Sanity.q{1,2,3}_matrices` cross-check |
| φ, ψ, H, τ | eq:witnesses, eq:ideals | `phi`, `psi`, `H`, `tau` | Faithful (O_s uses k.val+1; L_s uses s.val). Sanity q=1,2,3 |
| p* | θ-protected allocation in proof of prop:rho-triangle | `pstar = alloc q pstarParams` | Its definition is irrelevant: Main proves it is in the core, protected, positive |
| M^ℓ | eq:family: identity + A(j₁,j₂)=2, B(j₁,j₃)=1, C(j₂,j₃)=2 on e₀=(0,ℓ,2ℓ), e_s=(s,ℓ+s,s−1) | `spec`, `e3`, `subA/B/C`, `Msub`, `Psp` | Faithful. Sanity ℓ=1,2,3 |
| Subsidy | s(M)=min{y(N)−T : y ∈ ℝ^N, y_i ≥ H_i/3, y(t) ≥ w(t)} | `SubsidyFeasible M H y`; min expressed as witness + lower bound, H any core-max vector | Faithful up to ℚ |
| ω(M,P), k | w(P)+⅓Σ_U H_i − T; k = m−|P| | written out in `subsidy_omega`; k encoded as |U| = 3(ℓ+1) | Faithful (|U| = 3k for a matching; Psp is a matching by `sub_spec`, L27, not restated in Main) |
| Path market / trading network for B.1(b) | Section 5 + App. B | `Trade = (s,i,j)`, seller (s,i), buyer (s+1,j), value credited to buyer; `PathMarket.u` by sector; `Allowed`; `best`, `W`; `totalValue = Σ_p u_p` | Faithful. Players outside C contribute u(∅)=0 to `totalValue`, so summing over all players is harmless |
| Penalised valuations | u(S), u(B), u(B,S) of App. B | `uFirst`, `uLast`, `uInterior`, `maxOr0` (max over ∅ = 0) | Faithful |
| Exchange / M♮-concavity | eq:exchange for all Z₁,Z₂ ⊆ E, i ∈ Z₁\Z₂ | `ExchangeAt` (disjunction form of the max), `MNatConcave E g` | Faithful; this is Murota's M♮ exchange axiom |
| Reversal of trades | replaces g by Z ↦ g(E\Z) | encoded directly as `fun Z => g (E \ Z)` | Correct for disjoint X, Y (g(E\Z) = u(X\Z, Z∩Y) is the reversed valuation); the reversed valuation itself is not defined |
| g, h = f·a | proof of B.1(a) | `gOf X Y u Z = u (Z∩X) (Y\Z)`, `fa` | Faithful |

## 2. The 18 theorems

| # | Paper (label) | Lean summary | Verdict |
|---|---|---|---|
| 1 | lem:triangle, T = 6q+1 | `(Mq q).v univ = 6q+1` | FAITHFUL |
| 2 | lem:triangle, diagonal matching optimal | `IsMatching diag ∧ Σ_diag worth = v univ` | FAITHFUL |
| 3 | lem:triangle, φ ∈ core | `phi q ∈ (Mq q).core` | FAITHFUL |
| 4 | lem:triangle, ψ ∈ core | `psi q ∈ (Mq q).core` | FAITHFUL |
| 5 | lem:triangle, φ ≥ τ | `∀ i, 1/(3(q+1)) ≤ phi q i` | FAITHFUL |
| 6 | lem:triangle, every team worth ≤ 5 | `∀ t, worth t ≤ 5` | FAITHFUL |
| 7 | prop:rho-triangle, eq:ideals | `∀ i, IsCoreMax (Mq q) i (H q i)` | FAITHFUL (ℚ) |
| 8 | prop:target: H_{c_{L₀}} = 1, x_{c_{L₀}} = 1/(3(q+1)) | `IsCoreMax (2, L 0) 1 ∧ ∀ x, IsLeximin core x → x (2, L 0) = τ` | WEAKER: conditional on the leximin point existing; existence (Vazirani Lemma 3) and its rationality not formalized |
| 9 | prop:rho-triangle + thm:class(b): ρ = 1/(2q+3), positive protected allocation exists | p* ∈ core, 1/(2q+3)-protected w.r.t. `H q`, positive; ∀ θ p ∈ core protected ⇒ θ ≤ 1/(2q+3) | FAITHFUL (with #7 identifying `H q` as the core maxima; ℚ) |
| 10 | eq:familyvalues, T = 3(2ℓ+1) | `(Msub ℓ).v univ = 3(2ℓ+1)` | FAITHFUL |
| 11 | eq:familyvalues, H_i = 3 | `∀ i, IsCoreMax (Msub ℓ) i 3` | FAITHFUL (ℚ) |
| 12 | prop:family, admissible | `0 < v univ ∧ core.Nonempty` | FAITHFUL |
| 13 | eq:familyvalues, s(M^ℓ) = 2ℓ | for any core-max vector H: `ystar` feasible with y(N)−T = 2ℓ, and every feasible y has y(N)−T ≥ 2ℓ | FAITHFUL (ℚ) |
| 14 | prop:family, k = ℓ+1, ω = 2ℓ, equality in eq:integral | ω-formula = 2ℓ; |U| = 3(ℓ+1); 2ℓ = 2(k−1)/(3(2k−1))·T at k=ℓ+1 | FAITHFUL (k via |U|/3; matching property of P in L27) |
| 15 | lem:network(a), sector 1, and reversed | `MNatConcave Y (gOf ∅ Y uFirst)` and its reversal, P > 0 | WEAKER: stops at eq:exchange; "fully substitutable (HKK Def. C.1)" not formalized; P ∈ ℚ |
| 16 | lem:network(a), sector K, and reversed | same for `uLast`, X arbitrary, w ≥ 0 | WEAKER: as #15; P, w ∈ ℚ |
| 17 | lem:network(a), interior, and reversed | same for `uInterior` on E = X ∪ Y, `Disjoint X Y`, w ≥ 0 | WEAKER: as #15; P, w ∈ ℚ |
| 18 | lem:network(b), both sentences | for every `PathMarket` (K = n+2 ≥ 2) and P > W: non-allowed Ψ ⇒ totalValue ≤ W − P; ∀ C, max over Ψ ⊆ tradesIn C of totalValue = v C | FAITHFUL for ℚ-valued pair values (paper allows real ones); "< 0" follows from P > W |

## 3. The four flagged concerns

- **(i) B.1(a).** Real gap. Lean certifies the exchange inequality (M♮-concavity) of g and of
  Z ↦ g(E\Z) for the three valuation types. Two steps are cited: M♮-concave ⇒ gross
  substitutes (Fujishige–Yang 2003), and the translation of gross substitutes for g into
  HKK Definition C.1 for u through the demand correspondence (B,S) ↦ Z. "Fully substitutable"
  is not a Lean statement. Must be stated.
- **(ii) Leximin existence.** Real gap, but narrow. `triangle_target` is "every leximin point
  pays τ"; it would be vacuous if no leximin point of the ℚ-core existed. The real leximin
  exists (cited) and is rational (successive LPs with rational data), and then it satisfies
  `IsLeximin` on the ℚ-core, so the Lean result applies to it. Neither fact is formalized.
  Must be stated.
- **(iii) Prop. simplex.** Real gap, larger than the flag says. Prop. simplex is not one of the
  18 main theorems at all. Only the direction "every solution of eq:simplex gives a core
  allocation" exists, as the internal lemma L09 `tri_alloc_mem_core`. Pieces of the converse
  (L13 diagonal tightness, L14 common α, L15 coverage of E_s, N_s) are proved for use in the
  upper bounds, but the map p ↦ parameters, bijectivity, the inverse and the dimension 4q+2
  are not stated. The README must not list prop:simplex as certified.
- **(iv) q, ℓ ≥ 0.** Not a gap. The Lean statements cover q, ℓ ≥ 1 and also the degenerate
  q = 0 / ℓ = 0 cases, so they are stronger. Nothing to disclose beyond "for all q, ℓ ≥ 0".

## 4. Traps checked

- **ℚ vs ℝ.** Every allocation, θ, y and all data are in ℚ. For M_q and M^ℓ (integer data) the
  ℚ statements imply the ℝ statements: ∃-parts transfer directly (the ℚ-core is the ℝ-core
  intersected with ℚ^N, same v), and ∀-parts transfer because rational points are dense in a
  nonempty rational polyhedron. That argument is not formalized. For B.1 the restriction is a
  real narrowing: P, w and the path matrices must be rational, whereas the paper allows reals.
  Must be stated.
- **Fin indexing.** Checked φ, triB, triC, `(2, Lab.L 0)` = c_{L₀}, `Fin.last` sectors,
  `spec`/`e3` labels. No off-by-one.
- **≤ vs <.** `M.W < P` matches P > W; `0 < P` in (a); `θ ≤ 1/(2q+3)` correct direction; φ ≥ τ
  non-strict as in the paper. OK.
- **Core constraints.** None missing (see §1).
- **Vacuous hypotheses.** Theorems 1–14 have no hypotheses except #8's leximin premise
  (see (ii)) and #13/#14's `hH`, which is satisfiable: `H := fun _ => 3` by
  `subsidy_core_max` (#11). #15–#17: take P = 1, w = 0, X = Y = ∅ (or any disjoint X, Y).
  #18: any `PathMarket`, P = M.W + 1. `Sanity.lean` does not instantiate main-theorem
  hypotheses; it checks that the general definitions reproduce the q, ℓ = 1, 2, 3 files and
  that φ, ψ, p* parameters are feasible (`feasible_small`), which shows the `Params.Feasible`
  premise of L09 is satisfiable.
- **Scope.** The pilot covers the triangle only: thm:class(b) and the triangle instance of
  thm:class(a) (ρ ≤ 1/(2q+2) follows from #9; 3q+1 labels and entries in {0,1,2} are
  visible from the definitions). thm:class(a) for general cycles, thm:class(c), the
  "Application of Proposition C.2" paragraph and rem:fractional for general ℓ are not in the
  pilot.

## 5. Gap wording for the README

> The statements of lem:triangle, prop:target, prop:rho-triangle (including eq:ideals and
> thm:class(b)), prop:family (eq:familyvalues) and Lemma B.1 (lem:network) are
> Lean-certified for all q, ℓ ≥ 0, with these gaps:
> 1. All payoffs, protection levels and subsidies are rational (ℚ). For M_q and M^ℓ this is
>    equivalent to the real statement by a standard density argument, which is not
>    formalized. Lemma B.1 is certified only for rational P, pair values w and path matrices.
> 2. Prop. target: Lean proves that every leximin point of the core pays c_{L₀} exactly
>    1/(3(q+1)), and that H_{c_{L₀}} = 1. Existence (and rationality) of the leximin
>    allocation is cited from Vazirani (2025, Lemma 3), not formalized.
> 3. Lemma B.1(a): Lean proves the exchange inequality (eq:exchange), i.e. M♮-concavity of
>    g(Z) = u(Z∩X, Y\Z) and of Z ↦ g(E\Z), for all three valuation types. The step to "fully
>    substitutable" in the sense of Hatfield–Kojima–Kominers Definition C.1 (via
>    Fujishige–Yang 2003 and the demand correspondence (B,S) ↦ Z) is cited, not formalized.
> 4. Prop. simplex is not certified: only the direction "every solution of (eq:simplex)
>    gives a core allocation" is proved (lemma L09); the bijection, its inverse and the
>    dimension 4q+2 are not.
> 5. Not covered by the pilot: thm:class(a) for cycles other than the triangle,
>    thm:class(c), the "Application of Proposition C.2" paragraph and Remark rem:fractional
>    beyond ℓ = 1.
