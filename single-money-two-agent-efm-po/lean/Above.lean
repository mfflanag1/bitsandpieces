import Model

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

theorem ef_iff_utility_floor (m : Market G) (A : Finset G) (M x : ℝ) :
    EF m A M x ↔ total₁ m+M ≤ 2*u₁ m A x ∧ total₂ m+M ≤ 2*u₂ m A M x := by
  rw [fixed_partition_ef]
  unfold u₁ u₂ deficit₁ deficit₂
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

theorem ef_implies_efm (m : Market G) (A : Finset G) (M x : ℝ) (hx : Feasible M x)
    (he : EF m A M x) : EFM m A M x := by
  unfold EFM
  obtain ⟨h₁,h₂⟩ := he
  constructor
  · split
    · exact h₁
    · by_cases hz : Aᶜ = ∅
      · exact Or.inl hz
      · obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr hz
        have hs := worth_erase m.v₁ Aᶜ hg
        exact Or.inr ⟨g,hg,by linarith [m.h₁ g,hx.2]⟩
  · split
    · exact h₂
    · by_cases hz : A = ∅
      · exact Or.inl hz
      · obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr hz
        have hs := worth_erase m.v₂ A hg
        exact Or.inr ⟨g,hg,by linarith [m.h₂ g,hx.1]⟩

theorem welfare_cash_conserved (m : Market G) (A : Finset G) (M x : ℝ) :
    u₁ m A x+u₂ m A M x = own₁ m A+own₂ m A+M := by
  unfold u₁ u₂
  ring

/-- Maximize goods welfare over the finite partitions that admit a cash
split dominating the supplied baseline. -/
theorem dominating_integral_po (m : Market G) (A : Finset G) (M x : ℝ)
    (hx : Feasible M x) :
    ∃ (B : Finset G) (y : ℝ), Feasible M y ∧ IntegralPO m B M y ∧
      u₁ m A x ≤ u₁ m B y ∧ u₂ m A M x ≤ u₂ m B M y := by
  classical
  let S : Finset (Finset G) := Finset.univ.filter fun B =>
    ∃ y, Feasible M y ∧ u₁ m A x ≤ u₁ m B y ∧ u₂ m A M x ≤ u₂ m B M y
  have hS : S.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,le_rfl,le_rfl⟩⟩
  obtain ⟨B,hB,hMax⟩ := Finset.exists_max_image S (fun B => own₁ m B+own₂ m B) hS
  obtain ⟨y,hy,hby₁,hby₂⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B,y,hy,?_,hby₁,hby₂⟩
  intro C z hz hcz₁ hcz₂
  have hC : C ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,z,hz,hby₁.trans hcz₁,hby₂.trans hcz₂⟩
  have hW := hMax C hC
  have hc := welfare_cash_conserved m C M z
  have hb := welfare_cash_conserved m B M y
  exact ⟨by linarith,by linarith⟩

theorem above_threshold_ef_po (m : Market G) (M : ℝ) (hM : efThreshold m ≤ M) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ EF m A M x ∧ EFM m A M x ∧ IntegralPO m A M x := by
  obtain ⟨A,x,hx,hE⟩ := (ef_exists_iff m M).mpr hM
  obtain ⟨B,y,hy,hPO,h₁,h₂⟩ := dominating_integral_po m A M x hx
  obtain ⟨hA,hB⟩ := (ef_iff_utility_floor m A M x).mp hE
  have he : EF m B M y := (ef_iff_utility_floor m B M y).mpr ⟨by linarith,by linarith⟩
  exact ⟨B,y,hy,he,ef_implies_efm m B M y hy he,hPO⟩

end
end OneMoney

#print axioms OneMoney.ef_implies_efm
#print axioms OneMoney.dominating_integral_po
#print axioms OneMoney.above_threshold_ef_po
