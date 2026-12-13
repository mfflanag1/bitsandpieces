import Below

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

theorem swap_deficit₁ (m : Market G) (A : Finset G) :
    deficit₁ m.swap Aᶜ = deficit₂ m A := rfl

theorem swap_deficit₂ (m : Market G) (A : Finset G) :
    deficit₂ m.swap Aᶜ = deficit₁ m A := by
  simp [deficit₂,deficit₁,own₁,own₂,total₁,total₂,Market.swap]

theorem swap_surplus (m : Market G) (A : Finset G) :
    Surplus m.swap Aᶜ ↔ Surplus m A := by
  simp only [Surplus,swap_deficit₁,swap_deficit₂,add_comm]

theorem swap_stock (m : Market G) (A : Finset G) :
    stockNeeded m.swap Aᶜ = stockNeeded m A := by
  simp only [stockNeeded,swap_deficit₁,swap_deficit₂,max_comm (deficit₂ m A)]

theorem swap_feasible (M x : ℝ) (h : Feasible M x) : Feasible M (M-x) :=
  ⟨sub_nonneg.mpr h.2, by linarith [h.1]⟩

theorem swap_u₁ (m : Market G) (A : Finset G) (M x : ℝ) :
    u₁ m.swap Aᶜ (M-x) = u₂ m A M x := rfl

theorem swap_u₂ (m : Market G) (A : Finset G) (M x : ℝ) :
    u₂ m.swap Aᶜ M (M-x) = u₁ m A x := by
  simp [u₁,u₂,own₁,own₂,Market.swap]

theorem swap_efm (m : Market G) (A : Finset G) (M x : ℝ) :
    EFM m.swap Aᶜ M (M-x) ↔ EFM m A M x := by
  simp only [EFM,Market.swap,compl_compl,sub_sub_cancel,u₁,u₂,own₁,own₂,and_comm]

theorem swap_po_back (m : Market G) (A : Finset G) (M x : ℝ)
    (h : IntegralPO m.swap Aᶜ M (M-x)) : IntegralPO m A M x := by
  intro B y hy h₁ h₂
  have h' := h Bᶜ (M-y) (swap_feasible M y hy)
  rw [swap_u₁,swap_u₂,swap_u₁,swap_u₂] at h'
  exact ⟨(h' h₂ h₁).2,(h' h₂ h₁).1⟩

theorem swapped_lower (m : Market G) (D : ℝ) (h : GloballyLower m D) :
    GloballyLower m.swap D := by
  intro B hB
  have hS : Surplus m.swap Bᶜᶜ := by simpa using hB
  have hMin := h Bᶜ ((swap_surplus m Bᶜ).mp hS)
  rw [← swap_stock m Bᶜ] at hMin
  simpa using hMin

theorem below_threshold_fixed_endpoint (m : Market G) (hD : 0 < efThreshold m) :
    ∃ (B : Finset G) (cashToFirst : Bool), ∀ M : ℝ, 0 ≤ M → M < efThreshold m →
      let x := if cashToFirst then M else 0
      Feasible M x ∧ EFM m B M x ∧ IntegralPO m B M x := by
  let A := thresholdGoods m
  let D := efThreshold m
  have ⟨hS,hMin⟩ := threshold_certificate m
  have hD0 : 0 < D := hD
  have hS' : deficit₁ m A + deficit₂ m A ≤ 0 := hS
  have hExact : D = max 0 (max (deficit₁ m A) (deficit₂ m A)) := rfl
  have hx : 0 < max (deficit₁ m A) (deficit₂ m A) := by
    by_contra! h
    rw [hExact,max_eq_left h] at hD0
    exact (lt_irrefl _) hD0
  have hMx : D = max (deficit₁ m A) (deficit₂ m A) := hExact.trans (max_eq_right hx.le)
  by_cases h : deficit₂ m A ≤ deficit₁ m A
  · have h1 : deficit₁ m A = D := (hMx.trans (max_eq_left h)).symm
    have h2 : deficit₂ m A ≤ -D := by linarith
    obtain ⟨B,hB⟩ := below_oriented m D A hMin ⟨h1,h2⟩
    refine ⟨B,true,?_⟩
    intro M hM hBelow
    have hh := hB M hM hBelow
    exact ⟨⟨hM,le_rfl⟩,hh.1,hh.2.1⟩
  · have h1 : deficit₂ m A = D := (hMx.trans (max_eq_right (le_of_not_ge h))).symm
    have h2 : deficit₁ m A ≤ -D := by linarith
    have ho : OrientedMinimizer m.swap D Aᶜ := by
      unfold OrientedMinimizer
      rw [swap_deficit₁,swap_deficit₂]
      exact ⟨h1,h2⟩
    obtain ⟨B,hB⟩ := below_oriented m.swap D Aᶜ (swapped_lower m D hMin) ho
    refine ⟨Bᶜ,false,?_⟩
    intro M hM hBelow
    have hh := hB M hM hBelow
    have hF : EFM m.swap Bᶜᶜ M (M-0) := by simpa using hh.1
    have hP : IntegralPO m.swap Bᶜᶜ M (M-0) := by simpa using hh.2.1
    exact ⟨⟨le_rfl,hM⟩,(swap_efm m Bᶜ M 0).mp hF,swap_po_back m Bᶜ M 0 hP⟩

theorem exists_efm_integral_po (m : Market G) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ EFM m A M x ∧ IntegralPO m A M x := by
  by_cases h : efThreshold m ≤ M
  · obtain ⟨A,x,hx,_,hf,hP⟩ := above_threshold_ef_po m M h
    exact ⟨A,x,hx,hf,hP⟩
  · have h' := lt_of_not_ge h
    obtain ⟨A,b,hb⟩ := below_threshold_fixed_endpoint m (hM.trans_lt h')
    exact ⟨A,(if b then M else 0),hb M hM h'⟩

end
end OneMoney

#print axioms OneMoney.swap_efm
#print axioms OneMoney.swap_po_back
#print axioms OneMoney.below_threshold_fixed_endpoint
#print axioms OneMoney.exists_efm_integral_po
