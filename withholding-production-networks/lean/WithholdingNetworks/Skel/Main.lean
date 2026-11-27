import WithholdingNetworks.Skel.AllLemmas
import WithholdingNetworks.Skel.Table
import WithholdingNetworks.Skel.Sanity

/-!
# Withholding: the target theorems, assembled from the lemmas

The lemmas are in the files `L<NN>_*.lean`. See `STATEMENTS.md`.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-! ## Theorem 4.1 (`prod:upper`) -/

/-- **Theorem 4.1**, for the explicit rule (`prod:payment`) built on an ordered family of `K`
forms: for every integer `j ≥ 2` it is admissible with factor `κ_j(K)`, it pays zero at
profiles with `T = 0`, and for `K = 1` it pays `w · b_i`. -/
theorem thm41_rule {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d) (j : ℕ)
    (hj : 2 ≤ j) :
    AdmissibleU (Fm φ) (yForms (ι := ι) φ j) ∧ FactorU (Fm φ) (yForms (ι := ι) φ j) (kappaJ j φ.K) ∧
      (∀ b : ι → Fin d → ℝ, Nonneg b → Fm φ (agg b) = 0 → ∀ i, yForms φ j b i = 0) ∧
      (φ.K = 1 → ∀ b : ι → Fin d → ℝ, Nonneg b → ∀ i,
        yForms φ j b i = dot (φ.w ⟨0, φ.pos⟩) (b i)) :=
  ⟨y_admissible φ j hj, fun _ hb => y_budget φ hb j hj, fun _ hb h0 i => y_zero φ hb j h0 i,
    fun hK _ hb i => y_K_one φ hb j (by omega) hK i⟩

/-- **Theorem 4.1** (`prod:upper`, l. 797–806), finite part: for every min-linear technology
with `K = |V|` forms and every integer `j ≥ 2` there is an admissible rule with factor
`κ_j(K) = j + (log K + 2 log j + 1)/α_j`; profiles with `T = 0` receive zero; for `K = 1` the
rule pays `w · b_i`. -/
theorem thm41 {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Tech d) (j : ℕ) (hj : 2 ≤ j) :
    ∃ y : (ι → Fin d → ℝ) → ι → ℝ, AdmissibleU (F τ) y ∧ FactorU (F τ) y (kappaJ j τ.V.card) ∧
      (∀ b, Nonneg b → F τ (agg b) = 0 → ∀ i, y b i = 0) ∧
      (∀ w, τ.V = {w} → ∀ b, Nonneg b → ∀ i, y b i = dot w (b i)) := by
  obtain ⟨φ, hK, hF, hw⟩ := forms_of_tech τ
  have hFF : Fm φ = F τ := funext hF
  obtain ⟨h1, h2, h3, h4⟩ := thm41_rule (ι := ι) φ j hj
  refine ⟨yForms φ j, ?_, ?_, ?_, ?_⟩
  · rw [← hFF]; exact h1
  · rw [← hFF, ← hK]; exact h2
  · intro b hb h0 i
    exact h3 b hb (by rw [hFF]; exact h0) i
  · intro w hV b hb i
    have hK1 : φ.K = 1 := by rw [hK, hV, card_singleton]
    have hw0 : φ.w ⟨0, φ.pos⟩ = w := by
      have := hw ⟨0, φ.pos⟩
      rw [hV] at this
      exact mem_singleton.1 this
    rw [h4 hK1 b hb i, hw0]

/-! ## Proposition 4.5 (`marginal:baseline`) for every `F ∈ 𝔉_d` -/

/-- **Proposition 4.5** for every technology in `𝔉_d`: the grand-marginal rule is admissible,
withholding-proof for single owners, and `U_N ≤ min{d, n} T`. -/
theorem prop45_Fd {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) :
    AdmissibleU G (UG (ι := ι) G) ∧
      (∀ b : ι → Fin d → ℝ, Nonneg b → ∀ (i : ι) (δ : Fin d → ℝ), 0 ≤ δ → δ ≤ b i →
        UG G (Function.update b i (b i - δ)) i + G δ ≤ UG G b i) ∧
      (∀ b : ι → Fin d → ℝ, Nonneg b →
        ∑ i, UG G b i ≤ min (d : ℝ) (Fintype.card ι) * G (agg b)) := by
  refine ⟨⟨fun b hb i => (UG_basic hG hb i).1, fun b hb S => UG_cover hG hb S,
    fun b hb i a ha hab => UG_dp hG hb i a (fun e => ha e) (fun e => hab e)⟩,
    fun b hb i δ h0 h1 => UG_wp hG hb i δ h0 h1, fun b hb => ?_⟩
  have h1 := UG_budget_dim hG hb
  have h2 := UG_budget_owners hG hb
  rcases min_cases (d : ℝ) (Fintype.card ι) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

/-- **Proposition 4.5**, the bound `K T` for min-linear technologies (already proved in
`GrandMarginal.lean`; restated with `UG`). -/
theorem prop45_minLinear {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Tech d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, UG (F τ) b i ≤ min (min (d : ℝ) (Fintype.card ι)) τ.V.card * F τ (agg b) :=
  U_budget τ hb

/-- `𝔐_d ⊆ 𝔉_d` (l. 390). -/
theorem minLinear_mem_Fd {d : ℕ} (τ : Tech d) : IsFd (F τ) := fd_tech τ

/-- **Proposition F.1(a)** (`prod:uncapped`(a)) for every `F ∈ 𝔉_d`, without superadditivity as
a hypothesis: the two-owner Shapley payments sum to `F(b₁+b₂)` (factor one), are nonnegative,
cover all four coalitions, and are nondecreasing in the owner's own bundle. -/
theorem propF1a_Fd {d : ℕ} {G : (Fin d → ℝ) → ℝ} (hG : IsFd G) {b₁ b₂ : Fin d → ℝ}
    (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) :
    (shapley G b₁ b₂).1 + (shapley G b₁ b₂).2 = G (b₁ + b₂) ∧
      0 ≤ (shapley G b₁ b₂).1 ∧ 0 ≤ (shapley G b₁ b₂).2 ∧
      G 0 ≤ 0 ∧ G b₁ ≤ (shapley G b₁ b₂).1 ∧ G b₂ ≤ (shapley G b₁ b₂).2 ∧
      (∀ a, 0 ≤ a → a ≤ b₁ → (shapley G a b₂).1 ≤ (shapley G b₁ b₂).1) ∧
      (∀ a, 0 ≤ a → a ≤ b₂ → (shapley G b₁ a).2 ≤ (shapley G b₁ b₂).2) := by
  obtain ⟨hs, n1, n2, c1, c2, m1, m2⟩ := shapley_admissible G
    (fun x y hx hxy => hG.mono x y (fun e => hx e) (fun e => hxy e))
    (fun x hx => hG.nonneg x (fun e => hx e))
    (fun x y hx hy => fd_superadd hG x y (fun e => hx e) (fun e => hy e))
    (b₁ := b₁) (b₂ := b₂) (fun e => h₁ e) (fun e => h₂ e)
  exact ⟨hs, n1, n2, (fd_zero hG).le, c1, c2,
    fun a ha hab => m1 a (fun e => ha e) (fun e => hab e),
    fun a ha hab => m2 a (fun e => ha e) (fun e => hab e)⟩

/-! ## Lemma 4.7 (`lem:weighted-hierarchy`); Table 2 is in `Table.lean` -/

/-- **Lemma 4.7**. -/
theorem weighted_hierarchy {k m : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m)
    (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α) (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (κ : ℝ)
    (hy : AdmissibleS leoS y) (hf : FactorS leoS y κ) :
    Aval d0 m / ((1 + α) * Tcal d0 m k (Aval d0 m / α)) ≤ κ ∧
      Tcal d0 m k (Aval d0 m / α) ≤
        m * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 (Aval d0 m / α) 0))) :=
  lemma47 d0 hd0 hm hk α hα y κ hy hf

/-! ## Appendix E: the acyclic network -/

/-- **Appendix E**, eqs. (`dag:transport`), (`dag:mean`). -/
theorem dag_lower_bound {k m R : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m)
    (hR : 1 ≤ R) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α) (y : (DE k m R → ℝ) → DE k m R → ℝ) (κ : ℝ)
    (hy : AdmissibleS dagWorth y) (hf : FactorS dagWorth y κ) :
    Aval d0 m ≤ max (1 + α) ((m : ℝ) / R) * κ * Tcal d0 m k (Aval d0 m / α) ∧
      Tcal d0 m k (Aval d0 m / α) ≤
        m * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 (Aval d0 m / α) 0))) :=
  dag_bound d0 hd0 hm hR hk α hα y κ hy hf

/-- **Appendix E**, eq. (`dag:value`). -/
theorem dag_value {k m R : ℕ} [NeZero k] (hm : 1 ≤ m) (hR : 1 ≤ R) (H : Cfg k m)
    (hH : ∀ i, (H i).card < m) : dagWorth (dagProf (R := R) H) univ = Tv H :=
  dag_T_eq hm hR H hH

/-- **Appendix E**: the network is a simple directed acyclic graph. -/
theorem dag_simple_acyclic {k m R : ℕ} :
    (∀ e e' : DE k m R, dtl e = dtl e' → dhd e = dhd e' → e = e') ∧
      (∀ e : DE k m R, dtl e ≠ dhd e) ∧ ∃ rank : DV k m R → ℕ, ∀ e, rank (dtl e) < rank (dhd e) :=
  ⟨fun e e' => (dag_simple e e').1, fun e => (dag_simple e e).2, dag_acyclic⟩

/-- **Appendix E**: the number of structural cuts is `K = k χ_{m,R}` with
`1 ≤ χ_{m,R} ≤ 2^{2R+2m}`. -/
theorem dag_cut_count {k m R : ℕ} (hm : 0 < m) (hR : 0 < R) :
    numCuts (dtl (k := k) (m := m) (R := R)) dhd dsrc dsnk =
        k * numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk ∧
      1 ≤ numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk ∧
      numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk ≤ 2 ^ (2 * R + 2 * m) :=
  ⟨numCuts_series hm hR, chi_bounds.1, chi_bounds.2⟩

/-! ## Theorem 3.1, withholding-proof lower bound (Appendix B) -/

/-- The constant `c` of Theorem 3.1 exists and is unique in `(1/2, 1)` (even in `(0, ∞)`). -/
theorem thm31_c : ∃! c : ℝ, c ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ hW c = 1 := by
  obtain ⟨c, hc, hhc⟩ := c_exists
  refine ⟨c, ⟨hc, hhc⟩, fun c' ⟨hc', hhc'⟩ => ?_⟩
  have p : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, x ∈ Set.Ioi (0 : ℝ) := fun x hx =>
    lt_trans (by norm_num) hx.1
  exact hW_strictMono.injOn (p c' hc') (p c hc) (hhc'.trans hhc.symm)

/-- **Theorem 3.1**, `D_d^WP ≥ 1 + c(d-1)` (Appendix B), with `d = n + 2`: if every institution
with `n0` single-resource owners of each of the `d` resources and unit report intervals admits
a nonnegative covering rule that is withholding-proof for every coalition with factor `κ`, then
`κ ≥ 1 + c(d-1)`. -/
theorem thm31_wp_lower (n : ℕ) (κ : ℝ)
    (h : ∀ n0 : ℕ, ∃ y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ, WPAdm y κ) (c : ℝ) (hc : 0 < c)
    (hcc : hW c = 1) : 1 + c * ((n : ℝ) + 1) ≤ κ := by
  obtain ⟨hD, hh⟩ := wp_lower n κ h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hcD : c ≤ (κ - 1) / (n + 1) := by
    by_contra hlt
    push Not at hlt
    have := hW_strictMono (Set.mem_Ioi.2 hD) (Set.mem_Ioi.2 hc) hlt
    linarith
  rw [le_div_iff₀ hn] at hcD
  linarith

/-- **Theorem 3.1**, contrapositive form (l. 1742–1752): for every `κ < 1 + c(d-1)` some
finite institution with unit report intervals has no such rule with factor `κ`. -/
theorem thm31_wp_finite (n : ℕ) (c : ℝ) (hc : 0 < c) (hcc : hW c = 1) (κ : ℝ)
    (hκ : κ < 1 + c * ((n : ℝ) + 1)) :
    ∃ n0 : ℕ, ∀ y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ, ¬ WPAdm y κ := by
  by_contra hne
  push Not at hne
  have := thm31_wp_lower n κ hne c hc hcc
  linarith

end Withholding.Skel
