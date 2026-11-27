/-
Withholding / destruction-proofness, Proposition "Grand-marginal rule" (marginal:baseline),
for min-linear technologies `F(C) = min_{w ∈ V} w · C` with a finite nonempty family `V` of
nonnegative vectors.

`U_i(b) = F(C) - F(C - b_i)` is nonnegative, destruction-proof and withholding-proof for single
owners, covers every coalition, and `U_N(b) ≤ min{d, n, K} · F(C)` with `K = |V|`.
-/
import Mathlib

namespace Withholding.GrandMarginal

open Finset

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear form `w · x`. -/
def dot (w x : Fin d → ℝ) : ℝ := ∑ e, w e * x e

/-- A min-linear technology: a finite nonempty family of nonnegative forms. -/
structure Tech (d : ℕ) where
  V : Finset (Fin d → ℝ)
  ne : V.Nonempty
  nonneg : ∀ w ∈ V, ∀ e, 0 ≤ w e

variable (τ : Tech d)

/-- `F(x) = min_{w ∈ V} w · x`. -/
noncomputable def F (x : Fin d → ℝ) : ℝ := τ.V.inf' τ.ne (fun w => dot w x)

lemma F_le {x : Fin d → ℝ} {w : Fin d → ℝ} (hw : w ∈ τ.V) : F τ x ≤ dot w x := inf'_le _ hw

lemma exists_F_eq (x : Fin d → ℝ) : ∃ w ∈ τ.V, F τ x = dot w x :=
  exists_mem_eq_inf' τ.ne _

lemma dot_mono {w x y : Fin d → ℝ} (hw : ∀ e, 0 ≤ w e) (hxy : ∀ e, x e ≤ y e) :
    dot w x ≤ dot w y :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hxy e) (hw e)

lemma F_mono {x y : Fin d → ℝ} (hxy : ∀ e, x e ≤ y e) : F τ x ≤ F τ y :=
  le_inf' _ _ fun w hw => (F_le τ hw).trans (dot_mono (τ.nonneg w hw) hxy)

lemma F_nonneg {x : Fin d → ℝ} (hx : ∀ e, 0 ≤ x e) : 0 ≤ F τ x := by
  have := F_mono τ (x := 0) hx
  have h0 : F τ 0 = 0 := by
    apply le_antisymm
    · obtain ⟨w, hw⟩ := τ.ne
      exact (F_le τ hw).trans (by simp [dot])
    · exact le_inf' _ _ fun w _ => by simp [dot]
  linarith

lemma dot_add (w x y : Fin d → ℝ) : dot w (x + y) = dot w x + dot w y := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_sub (w x y : Fin d → ℝ) : dot w (x - y) = dot w x - dot w y := by
  simp [dot, mul_sub, sum_sub_distrib]

lemma dot_smul (w x : Fin d → ℝ) (c : ℝ) : dot w (c • x) = c * dot w x := by
  simp [dot, mul_sum]; exact sum_congr rfl fun e _ => by ring

lemma dot_sum (w : Fin d → ℝ) (S : Finset ι) (b : ι → Fin d → ℝ) :
    dot w (∑ i ∈ S, b i) = ∑ i ∈ S, dot w (b i) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  exact sum_comm

/-- Superadditivity `F(x + y) ≥ F(x) + F(y)`. -/
lemma F_superadd (x y : Fin d → ℝ) : F τ x + F τ y ≤ F τ (x + y) :=
  le_inf' _ _ fun w hw => by rw [dot_add]; exact add_le_add (F_le τ hw) (F_le τ hw)

/-- Homogeneity for nonnegative scalars. -/
lemma F_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin d → ℝ) : F τ (c • x) = c * F τ x := by
  obtain ⟨w, hw, hwx⟩ := exists_F_eq τ x
  apply le_antisymm
  · rw [hwx, ← dot_smul]; exact F_le τ hw
  · apply le_inf'
    intro w' hw'
    rw [dot_smul]
    exact mul_le_mul_of_nonneg_left (F_le τ hw') hc

/-- Aggregate report and the grand-marginal payment. -/
def agg (b : ι → Fin d → ℝ) : Fin d → ℝ := ∑ i, b i

noncomputable def U (b : ι → Fin d → ℝ) (i : ι) : ℝ := F τ (agg b) - F τ (agg b - b i)

/-- Domain: nonnegative bundles. -/
def Nonneg (b : ι → Fin d → ℝ) : Prop := ∀ i e, 0 ≤ b i e

lemma agg_sub_eq (b : ι → Fin d → ℝ) (i : ι) : agg b - b i = ∑ h ∈ univ.erase i, b h := by
  rw [agg, ← add_sum_erase _ _ (mem_univ i)]; abel

lemma agg_sub_nonneg {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) : ∀ e, 0 ≤ (agg b - b i) e := by
  intro e; rw [agg_sub_eq]; simp only [Finset.sum_apply]; exact sum_nonneg fun h _ => hb h e

lemma le_agg {b : ι → Fin d → ℝ} (hb : Nonneg b) (S : Finset ι) :
    ∀ e, (∑ i ∈ S, b i) e ≤ agg b e := by
  intro e
  simp only [agg, Finset.sum_apply]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun h _ _ => hb h e

theorem U_nonneg {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) : 0 ≤ U τ b i := by
  unfold U
  have : F τ (agg b - b i) ≤ F τ (agg b) := F_mono τ fun e => by simp [hb i e]
  linarith

/-- Reports after owner `i` replaces its bundle by `a`. -/
lemma agg_update (b : ι → Fin d → ℝ) (i : ι) (a : Fin d → ℝ) :
    agg (Function.update b i a) - Function.update b i a i = agg b - b i := by
  rw [agg_sub_eq, agg_sub_eq]
  exact sum_congr rfl fun h hh => by rw [Function.update_of_ne (ne_of_mem_erase hh)]

lemma agg_update' (b : ι → Fin d → ℝ) (i : ι) (a : Fin d → ℝ) :
    agg (Function.update b i a) = (agg b - b i) + a := by
  have := agg_update b i a
  rw [Function.update_self] at this
  rw [← this]; abel

/-- **Withholding-proof for single owners**: if owner `i` reports `b_i - δ` with
`0 ≤ δ ≤ b_i`, its payment falls by at least `F(δ)`. -/
theorem U_withholding {b : ι → Fin d → ℝ} (i : ι) (δ : Fin d → ℝ) :
    U τ (Function.update b i (b i - δ)) i + F τ δ ≤ U τ b i := by
  unfold U
  rw [agg_update, agg_update']
  have h := F_superadd τ (agg b - b i + (b i - δ)) δ
  have : agg b - b i + (b i - δ) + δ = agg b := by abel
  rw [this] at h
  linarith

/-- **Destruction-proof for single owners** (monotone in own report). -/
theorem U_dp {b : ι → Fin d → ℝ} (i : ι) {a : Fin d → ℝ} (_ha : ∀ e, 0 ≤ a e)
    (hab : ∀ e, a e ≤ b i e) : U τ (Function.update b i a) i ≤ U τ b i := by
  have h := U_withholding τ (b := b) i (b i - a)
  have : b i - (b i - a) = a := by abel
  rw [this] at h
  have := F_nonneg τ (x := b i - a) fun e => by simp [hab e]
  linarith

/-- **Coverage** of every coalition. -/
theorem U_cover {b : ι → Fin d → ℝ} (S : Finset ι) :
    F τ (∑ i ∈ S, b i) ≤ ∑ i ∈ S, U τ b i := by
  obtain ⟨w, hw, hwC⟩ := exists_F_eq τ (agg b)
  have hi : ∀ i, dot w (b i) ≤ U τ b i := by
    intro i
    unfold U
    have := F_le τ hw (x := agg b - b i)
    rw [dot_sub] at this
    linarith
  calc F τ (∑ i ∈ S, b i) ≤ dot w (∑ i ∈ S, b i) := F_le τ hw
    _ = ∑ i ∈ S, dot w (b i) := dot_sum w S b
    _ ≤ ∑ i ∈ S, U τ b i := sum_le_sum fun i _ => hi i

/-- **Budget in the number of owners**: `U_N ≤ n F(C)`. -/
theorem U_budget_owners {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, U τ b i ≤ Fintype.card ι * F τ (agg b) := by
  have : ∀ i, U τ b i ≤ F τ (agg b) := fun i => by
    unfold U; linarith [F_nonneg τ (agg_sub_nonneg hb i)]
  calc ∑ i, U τ b i ≤ ∑ _i : ι, F τ (agg b) := sum_le_sum fun i _ => this i
    _ = _ := by simp

/-- **Budget in the number of forms**: `U_N ≤ K F(C)`, `K = |V|`. -/
theorem U_budget_forms {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, U τ b i ≤ τ.V.card * F τ (agg b) := by
  classical
  set T := F τ (agg b)
  have hT : 0 ≤ T := F_nonneg τ fun e => by
    simp only [agg, Finset.sum_apply]; exact sum_nonneg fun h _ => hb h e
  choose w hwV hwF using fun i => exists_F_eq τ (agg b - b i)
  have hfib : ∑ i, U τ b i = ∑ v ∈ τ.V, ∑ i ∈ univ.filter (fun i => w i = v), U τ b i :=
    (sum_fiberwise_of_maps_to (fun i _ => hwV i) _).symm
  rw [hfib]
  have hgroup : ∀ v ∈ τ.V, ∑ i ∈ univ.filter (fun i => w i = v), U τ b i ≤ T := by
    intro v hv
    set G := univ.filter (fun i => w i = v)
    set A := dot v (agg b)
    have hA : T ≤ A := F_le τ hv
    have hval : ∀ i ∈ G, U τ b i = T - A + dot v (b i) := by
      intro i hi
      have hwi : w i = v := (mem_filter.1 hi).2
      unfold U
      rw [hwF i, hwi, dot_sub]
      ring
    rw [sum_congr rfl hval, sum_add_distrib, ← dot_sum]
    have hbG : dot v (∑ i ∈ G, b i) ≤ A := dot_mono (τ.nonneg v hv) (le_agg hb G)
    simp only [sum_const, nsmul_eq_mul]
    rcases G.eq_empty_or_nonempty with hG | hG
    · rw [hG]; simp [dot, hT]
    · have hc : (1 : ℝ) ≤ G.card := by exact_mod_cast hG.card_pos
      nlinarith
  calc ∑ v ∈ τ.V, ∑ i ∈ univ.filter (fun i => w i = v), U τ b i ≤ ∑ _v ∈ τ.V, T :=
        sum_le_sum hgroup
    _ = τ.V.card * T := by simp

/-- **Budget in the number of resources**: `U_N ≤ d F(C)`. -/
theorem U_budget_dim {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, U τ b i ≤ d * F τ (agg b) := by
  classical
  set C := agg b
  set T := F τ C
  have hC : ∀ e, 0 ≤ C e := fun e => by
    simp only [C, agg, Finset.sum_apply]; exact sum_nonneg fun h _ => hb h e
  have hT : 0 ≤ T := F_nonneg τ hC
  set P := univ.filter (fun e : Fin d => 0 < C e)
  set ρ : ι → ℝ := fun i => ∑ e ∈ P, b i e / C e
  have hbC : ∀ i e, b i e ≤ C e := fun i e => by
    have := le_agg hb {i} e; simpa using this
  -- `b_i ≤ ρ_i C` coordinatewise
  have hρ : ∀ i e, b i e ≤ ρ i * C e := by
    intro i e
    by_cases he : 0 < C e
    · have hmem : e ∈ P := mem_filter.2 ⟨mem_univ _, he⟩
      have h1 : b i e / C e ≤ ρ i :=
        single_le_sum (f := fun e => b i e / C e)
          (fun e' he' => div_nonneg (hb i e') (hC e')) hmem
      have := (div_le_iff₀ he).1 h1
      linarith
    · have hCe : C e = 0 := le_antisymm (not_lt.1 he) (hC e)
      have : b i e = 0 := le_antisymm (hCe ▸ hbC i e) (hb i e)
      rw [this, hCe, mul_zero]
  have hUi : ∀ i, U τ b i ≤ ρ i * T := by
    intro i
    have hρ0 : 0 ≤ ρ i := sum_nonneg fun e _ => div_nonneg (hb i e) (hC e)
    unfold U
    by_cases h1 : 1 ≤ ρ i
    · have := F_nonneg τ (agg_sub_nonneg hb i)
      nlinarith
    · push Not at h1
      have hmono : F τ ((1 - ρ i) • C) ≤ F τ (C - b i) :=
        F_mono τ fun e => by simp; linarith [hρ i e]
      rw [F_smul τ (by linarith)] at hmono
      linarith
  have hsum : ∑ i, ρ i ≤ d := by
    simp only [ρ]
    rw [sum_comm]
    have : ∀ e ∈ P, ∑ i, b i e / C e = 1 := by
      intro e he
      have hpos := (mem_filter.1 he).2
      rw [← sum_div]
      have : ∑ i, b i e = C e := by simp [C, agg, Finset.sum_apply]
      rw [this, div_self hpos.ne']
    rw [sum_congr rfl this]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have := card_le_univ P
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ i, U τ b i ≤ ∑ i, ρ i * T := sum_le_sum fun i _ => hUi i
    _ = (∑ i, ρ i) * T := by rw [sum_mul]
    _ ≤ d * T := mul_le_mul_of_nonneg_right hsum hT

/-- **Combined budget**: `U_N ≤ min{d, n, K} · F(C)`. -/
theorem U_budget {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, U τ b i ≤ min (min (d : ℝ) (Fintype.card ι)) τ.V.card * F τ (agg b) := by
  have h1 := U_budget_dim τ hb
  have h2 := U_budget_owners τ hb
  have h3 := U_budget_forms τ hb
  rcases min_cases (d : ℝ) (Fintype.card ι) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    rcases min_cases _ (τ.V.card : ℝ) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption

/-! ## Two owners: the Shapley payments (Proposition "Two owners; the cap", part (a)) -/

section TwoOwners

variable (G : (Fin d → ℝ) → ℝ)

/-- Shapley payments for two owners: `P_1 = [F(b_1) + F(b_1+b_2) - F(b_2)]/2`, and
symmetrically for owner 2. -/
noncomputable def shapley (b₁ b₂ : Fin d → ℝ) : ℝ × ℝ :=
  ((G b₁ + G (b₁ + b₂) - G b₂) / 2, (G b₂ + G (b₁ + b₂) - G b₁) / 2)

/-- For any technology that is monotone, nonnegative on the orthant and superadditive
(every `F ∈ 𝔉_d` is), the Shapley payments are nonnegative, sum to `F(b₁+b₂)` (factor one),
cover both singletons, and each is nondecreasing in its owner's own bundle. -/
theorem shapley_admissible
    (hmono : ∀ x y : Fin d → ℝ, (∀ e, 0 ≤ x e) → (∀ e, x e ≤ y e) → G x ≤ G y)
    (hnn : ∀ x : Fin d → ℝ, (∀ e, 0 ≤ x e) → 0 ≤ G x)
    (hsup : ∀ x y : Fin d → ℝ, (∀ e, 0 ≤ x e) → (∀ e, 0 ≤ y e) → G x + G y ≤ G (x + y))
    {b₁ b₂ : Fin d → ℝ} (h₁ : ∀ e, 0 ≤ b₁ e) (h₂ : ∀ e, 0 ≤ b₂ e) :
    (shapley G b₁ b₂).1 + (shapley G b₁ b₂).2 = G (b₁ + b₂) ∧
    0 ≤ (shapley G b₁ b₂).1 ∧ 0 ≤ (shapley G b₁ b₂).2 ∧
    G b₁ ≤ (shapley G b₁ b₂).1 ∧ G b₂ ≤ (shapley G b₁ b₂).2 ∧
    (∀ a : Fin d → ℝ, (∀ e, 0 ≤ a e) → (∀ e, a e ≤ b₁ e) →
      (shapley G a b₂).1 ≤ (shapley G b₁ b₂).1) ∧
    (∀ a : Fin d → ℝ, (∀ e, 0 ≤ a e) → (∀ e, a e ≤ b₂ e) →
      (shapley G b₁ a).2 ≤ (shapley G b₁ b₂).2) := by
  have h12 : ∀ e, 0 ≤ (b₁ + b₂) e := fun e => by simp; linarith [h₁ e, h₂ e]
  have hs := hsup b₁ b₂ h₁ h₂
  have m1 := hmono b₂ (b₁ + b₂) h₂ (fun e => by simp; linarith [h₁ e])
  have m2 := hmono b₁ (b₁ + b₂) h₁ (fun e => by simp; linarith [h₂ e])
  have n1 := hnn b₁ h₁
  have n2 := hnn b₂ h₂
  refine ⟨by simp [shapley]; ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shapley]; linarith
  · simp only [shapley]; linarith
  · simp only [shapley]; linarith
  · simp only [shapley]; linarith
  · intro a ha hab
    have := hmono a b₁ ha hab
    have := hmono (a + b₂) (b₁ + b₂) (fun e => by simp; linarith [ha e, h₂ e])
      (fun e => by simp; linarith [hab e])
    simp only [shapley]; linarith
  · intro a ha hab
    have := hmono a b₂ ha hab
    have := hmono (b₁ + a) (b₁ + b₂) (fun e => by simp; linarith [ha e, h₁ e])
      (fun e => by simp; linarith [hab e])
    simp only [shapley]; linarith

/-- Min-linear technologies satisfy the hypotheses of `shapley_admissible`. -/
theorem shapley_admissible_minLinear (τ : Tech d) {b₁ b₂ : Fin d → ℝ}
    (h₁ : ∀ e, 0 ≤ b₁ e) (h₂ : ∀ e, 0 ≤ b₂ e) :
    (shapley (F τ) b₁ b₂).1 + (shapley (F τ) b₁ b₂).2 = F τ (b₁ + b₂) ∧
    F τ b₁ ≤ (shapley (F τ) b₁ b₂).1 ∧ F τ b₂ ≤ (shapley (F τ) b₁ b₂).2 := by
  obtain ⟨hsum, -, -, hc1, hc2, -, -⟩ := shapley_admissible (F τ)
    (fun x y _ hxy => F_mono τ hxy) (fun x hx => F_nonneg τ hx)
    (fun x y _ _ => F_superadd τ x y) h₁ h₂
  exact ⟨hsum, hc1, hc2⟩

end TwoOwners

end Withholding.GrandMarginal
