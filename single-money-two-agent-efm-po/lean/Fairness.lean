import Rates

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The standard no-envy-or-one-deletion clause if the opposite cash is
zero, with full no-envy required if the opposite cash is positive. -/
def StandardEFM (m : Market G) (A : Finset G) (M x : ℝ) : Prop :=
  (if 0 < M-x then worth m.v₁ Aᶜ+(M-x) ≤ u₁ m A x else
     worth m.v₁ Aᶜ ≤ u₁ m A x ∨ ∃ g ∈ Aᶜ, worth m.v₁ (Aᶜ.erase g) ≤ u₁ m A x) ∧
  (if 0 < x then worth m.v₂ A+x ≤ u₂ m A M x else
     worth m.v₂ A ≤ u₂ m A M x ∨ ∃ g ∈ A, worth m.v₂ (A.erase g) ≤ u₂ m A M x)

omit [Fintype G] in
theorem cashless_efm_iff (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) (A : Finset G)
    (U : ℝ) (hU : 0 ≤ U) :
    (A = ∅ ∨ ∃ g ∈ A, worth v (A.erase g) ≤ U) ↔
      worth v A ≤ U ∨ ∃ g ∈ A, worth v (A.erase g) ≤ U := by
  constructor
  · rintro (rfl|h)
    · exact Or.inl (by simpa [worth] using hU)
    · exact Or.inr h
  · rintro (h|h)
    · by_cases he : A = ∅
      · exact Or.inl he
      · obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hEr := worth_erase v A hg
        exact Or.inr ⟨g,hg,by linarith [hv g]⟩
    · exact Or.inr h

theorem efm_iff_standard (m : Market G) (A : Finset G) (M x : ℝ) (h : Feasible M x) :
    EFM m A M x ↔ StandardEFM m A M x := by
  have h₁ : 0 ≤ u₁ m A x := add_nonneg (worth_nonneg m.v₁ m.h₁ A) h.1
  have h₂ : 0 ≤ u₂ m A M x := add_nonneg (worth_nonneg m.v₂ m.h₂ Aᶜ) (sub_nonneg.mpr h.2)
  simp only [EFM,StandardEFM,cashless_efm_iff m.v₁ m.h₁ Aᶜ _ h₁,
    cashless_efm_iff m.v₂ m.h₂ A _ h₂]

/-- EFXM in the any-item sense (even zero-valued items would count):
if the other has no cash, either no envy or every deletion suffices. -/
def EFXM (m : Market G) (A : Finset G) (M x : ℝ) : Prop :=
  (if 0 < M-x then worth m.v₁ Aᶜ+(M-x) ≤ u₁ m A x else
     worth m.v₁ Aᶜ ≤ u₁ m A x ∨ ∀ g ∈ Aᶜ, worth m.v₁ (Aᶜ.erase g) ≤ u₁ m A x) ∧
  (if 0 < x then worth m.v₂ A+x ≤ u₂ m A M x else
     worth m.v₂ A ≤ u₂ m A M x ∨ ∀ g ∈ A, worth m.v₂ (A.erase g) ≤ u₂ m A M x)

theorem ef_implies_efxm (m : Market G) (A : Finset G) (M x : ℝ) (h : Feasible M x)
    (he : EF m A M x) : EFXM m A M x := by
  unfold EFXM
  obtain ⟨h₁,h₂⟩ := he
  constructor
  · split
    · exact h₁
    · exact Or.inl (by linarith [h.2])
  · split
    · exact h₂
    · exact Or.inl (by linarith [h.1])

theorem endpoint_efxm (m : Market G) (D : ℝ) (A : Finset G) (M : ℝ)
    (hPos : ∀ g, 0 < m.v₁ g) (hM : 0 ≤ M) (hBelow : M < D)
    (hmin : GloballyLower m D) (hA : OrientedMinimizer m D A) :
    EFXM m A M M := by
  obtain ⟨hR,hNo⟩ := endpoint_positive_removals m D A M hM hBelow hmin hA
  unfold EFXM
  simp only [sub_self,lt_irrefl,if_false]
  refine ⟨Or.inr (fun g hg => hR g hg (hPos g)),?_⟩
  split
  · exact hNo
  · exact Or.inl (by linarith)

theorem swap_efxm (m : Market G) (A : Finset G) (M x : ℝ) :
    EFXM m.swap Aᶜ M (M-x) ↔ EFXM m A M x := by
  simp only [EFXM,Market.swap,compl_compl,sub_sub_cancel,u₁,u₂,own₁,own₂,and_comm]

theorem oriented_threshold_either (m : Market G) (h : 0 < efThreshold m) :
    OrientedMinimizer m (efThreshold m) (thresholdGoods m) ∨
      OrientedMinimizer m.swap (efThreshold m) (thresholdGoods m)ᶜ := by
  let A := thresholdGoods m
  let D := efThreshold m
  have hS : deficit₁ m A+deficit₂ m A ≤ 0 := (threshold_certificate m).1
  have hD : 0 < D := h
  have hEq : D = max 0 (max (deficit₁ m A) (deficit₂ m A)) := rfl
  have hMx : 0 < max (deficit₁ m A) (deficit₂ m A) := by
    by_contra! hz
    rw [hEq,max_eq_left hz] at hD
    exact (lt_irrefl _) hD
  have hv : D = max (deficit₁ m A) (deficit₂ m A) := hEq.trans (max_eq_right hMx.le)
  by_cases hA : deficit₂ m A ≤ deficit₁ m A
  · have h₁ := hv.trans (max_eq_left hA)
    exact Or.inl ⟨h₁.symm,by linarith⟩
  · have h₂ := hv.trans (max_eq_right (le_of_not_ge hA))
    apply Or.inr
    unfold OrientedMinimizer
    rw [swap_deficit₁,swap_deficit₂]
    exact ⟨h₂.symm,by linarith⟩

theorem exists_efxm_integral_po (m : Market G) (M : ℝ) (hM : 0 ≤ M)
    (h₁ : ∀ g, 0 < m.v₁ g) (h₂ : ∀ g, 0 < m.v₂ g) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ EFXM m A M x ∧ IntegralPO m A M x := by
  by_cases h : efThreshold m ≤ M
  · obtain ⟨A,x,hx,he,_,hp⟩ := above_threshold_ef_po m M h
    exact ⟨A,x,hx,ef_implies_efxm m A M x hx he,hp⟩
  · have hBelow := lt_of_not_ge h
    let D := efThreshold m
    have hMin : GloballyLower m D := (threshold_certificate m).2
    rcases oriented_threshold_either m (hM.trans_lt hBelow) with h1|h2
    · obtain ⟨B,hB,hTie⟩ := oriented_tiebreak m D _ h1
      exact ⟨B,M,⟨hM,le_rfl⟩,endpoint_efxm m D B M h₁ hM hBelow hMin hB,
        endpoint_integral_po m D B M hM hBelow hMin hB hTie⟩
    · obtain ⟨B,hB,hTie⟩ := oriented_tiebreak m.swap D _ h2
      have hMin' := swapped_lower m D hMin
      have hF : EFXM m.swap Bᶜᶜ M (M-0) := by
        simpa using endpoint_efxm m.swap D B M h₂ hM hBelow hMin' hB
      have hP : IntegralPO m.swap Bᶜᶜ M (M-0) := by
        simpa using endpoint_integral_po m.swap D B M hM hBelow hMin' hB hTie
      exact ⟨Bᶜ,0,⟨le_rfl,hM⟩,(swap_efxm m Bᶜ M 0).mp hF,swap_po_back m Bᶜ M 0 hP⟩

def RawEFXM (r : RawMarket G) (A : Finset G) (M x : ℝ) : Prop :=
  (if 0 < M-x then worth r.v₁ Aᶜ+r.c₁*(M-x) ≤ rawU₁ r A x else
     worth r.v₁ Aᶜ ≤ rawU₁ r A x ∨ ∀ g ∈ Aᶜ, worth r.v₁ (Aᶜ.erase g) ≤ rawU₁ r A x) ∧
  (if 0 < x then worth r.v₂ A+r.c₂*x ≤ rawU₂ r A M x else
     worth r.v₂ A ≤ rawU₂ r A M x ∨ ∀ g ∈ A, worth r.v₂ (A.erase g) ≤ rawU₂ r A M x)

theorem raw_efxm_iff_normalized (r : RawMarket G) (A : Finset G) (M x : ℝ) :
    RawEFXM r A M x ↔ EFXM r.normalized A M x := by
  simp only [RawEFXM,EFXM,scale_rawU₁,scale_rawU₂,scale_worth₁,scale_worth₂,← mul_add,
    mul_le_mul_iff_right₀ r.hc₁,mul_le_mul_iff_right₀ r.hc₂]

theorem raw_exists_efxm_integral_po (r : RawMarket G) (M : ℝ) (hM : 0 ≤ M)
    (h₁ : ∀ g, 0 < r.v₁ g) (h₂ : ∀ g, 0 < r.v₂ g) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ RawEFXM r A M x ∧ RawIntegralPO r A M x := by
  simpa only [raw_efxm_iff_normalized,raw_po_iff_normalized] using
    exists_efxm_integral_po r.normalized M hM (fun g => div_pos (h₁ g) r.hc₁)
      (fun g => div_pos (h₂ g) r.hc₂)

end
end OneMoney

#print axioms OneMoney.efm_iff_standard
#print axioms OneMoney.endpoint_efxm
#print axioms OneMoney.exists_efxm_integral_po
#print axioms OneMoney.raw_efxm_iff_normalized
#print axioms OneMoney.raw_exists_efxm_integral_po
