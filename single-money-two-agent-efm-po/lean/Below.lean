import Above

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

def GloballyLower (m : Market G) (D : ℝ) : Prop :=
  ∀ B, Surplus m B → D ≤ stockNeeded m B

def OrientedMinimizer (m : Market G) (D : ℝ) (A : Finset G) : Prop :=
  deficit₁ m A = D ∧ deficit₂ m A ≤ -D

theorem oriented_tiebreak (m : Market G) (D : ℝ) (A : Finset G) (hA : OrientedMinimizer m D A) :
    ∃ B, OrientedMinimizer m D B ∧ ∀ C, OrientedMinimizer m D C → own₂ m C ≤ own₂ m B := by
  classical
  let S := (Finset.univ : Finset (Finset G)).filter (OrientedMinimizer m D)
  have hS : S.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩⟩
  obtain ⟨B,hB,hMax⟩ := Finset.exists_max_image S (own₂ m) hS
  exact ⟨B,(Finset.mem_filter.mp hB).2,fun C hC =>
    hMax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩)⟩

theorem first_deficit_insert (m : Market G) (A : Finset G) {g : G} (hg : g ∉ A) :
    deficit₁ m (insert g A) = deficit₁ m A-2*m.v₁ g := by
  unfold deficit₁ own₁ worth
  rw [Finset.sum_insert hg]
  ring

theorem positive_item_ge_threshold (m : Market G) (D : ℝ) (A : Finset G)
    (hD : 0 < D) (hmin : GloballyLower m D) (hA : deficit₁ m A = D) {g : G}
    (hg : g ∈ Aᶜ) (hPos : 0 < m.v₁ g) : D ≤ m.v₁ g := by
  by_contra! hgD
  let B := insert g A
  have hB : deficit₁ m B = D-2*m.v₁ g := by
    rw [first_deficit_insert m A (Finset.mem_compl.mp hg),hA]
  have hLo : -D < deficit₁ m B := by linarith
  have hHi : deficit₁ m B < D := by linarith
  rcases surplus_either m B with hS|hS
  · have hS' : deficit₁ m B+deficit₂ m B ≤ 0 := hS
    exact (not_lt_of_ge (hmin B hS)) (max_lt hD (max_lt hHi (by linarith)))
  · have hS' : deficit₁ m Bᶜ+deficit₂ m Bᶜ ≤ 0 := hS
    have h₁ : deficit₁ m Bᶜ < D := by rw [deficit₁_compl]; linarith
    rw [deficit₁_compl] at hS'
    exact (not_lt_of_ge (hmin Bᶜ hS)) (max_lt hD (max_lt h₁ (by linarith)))

theorem positive_opposite_item_exists (m : Market G) (A : Finset G) (hD : 0 < deficit₁ m A) :
    ∃ g ∈ Aᶜ, 0 < m.v₁ g := by
  classical
  by_contra! h
  have hz : worth m.v₁ Aᶜ = 0 := Finset.sum_eq_zero fun g hg => le_antisymm (h g hg) (m.h₁ g)
  have hc := worth_compl m.v₁ A
  have hw := worth_nonneg m.v₁ m.h₁ A
  unfold deficit₁ total₁ own₁ at hD
  linarith

theorem endpoint_positive_removals (m : Market G) (D : ℝ) (A : Finset G) (M : ℝ)
    (hM : 0 ≤ M) (hBelow : M < D) (hmin : GloballyLower m D) (hA : OrientedMinimizer m D A) :
    (∀ g ∈ Aᶜ, 0 < m.v₁ g → worth m.v₁ (Aᶜ.erase g) ≤ u₁ m A M) ∧
      worth m.v₂ A+M ≤ u₂ m A M M := by
  obtain ⟨hd₁,hd₂⟩ := hA
  have hD : 0 < D := lt_of_le_of_lt hM hBelow
  have hC₁ := worth_compl m.v₁ A
  have hC₂ := worth_compl m.v₂ A
  constructor
  · intro g hg hp
    have hGe := positive_item_ge_threshold m D A hD hmin hd₁ hg hp
    have hEr := worth_erase m.v₁ Aᶜ hg
    unfold deficit₁ total₁ own₁ at hd₁
    unfold u₁ own₁
    linarith
  · unfold deficit₂ total₂ own₂ at hd₂
    unfold u₂ own₂
    linarith

theorem endpoint_efm (m : Market G) (D : ℝ) (A : Finset G) (M : ℝ)
    (hM : 0 ≤ M) (hBelow : M < D) (hmin : GloballyLower m D) (hA : OrientedMinimizer m D A) :
    EFM m A M M := by
  obtain ⟨hR,hNo⟩ := endpoint_positive_removals m D A M hM hBelow hmin hA
  have hd₁ := hA.1
  obtain ⟨g,hg,hgP⟩ := positive_opposite_item_exists m A (by rw [hd₁]; linarith)
  unfold EFM
  simp only [sub_self,lt_irrefl,if_false]
  refine ⟨Or.inr ⟨g,hg,hR g hg hgP⟩,?_⟩
  split
  · exact hNo
  · by_cases he : A = ∅
    · exact Or.inl he
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hEr := worth_erase m.v₂ A ha
      exact Or.inr ⟨a,ha,by linarith [m.h₂ a]⟩

theorem endpoint_integral_po (m : Market G) (D : ℝ) (A : Finset G) (M : ℝ)
    (hM : 0 ≤ M) (hBelow : M < D) (hmin : GloballyLower m D) (hA : OrientedMinimizer m D A)
    (hTie : ∀ C, OrientedMinimizer m D C → own₂ m C ≤ own₂ m A) :
    IntegralPO m A M M := by
  intro B y hF hE₁ hE₂
  by_contra! hReverse
  have hSum : own₁ m A+own₂ m A < own₁ m B+own₂ m B := by
    have hW₁ := welfare_cash_conserved m A M M
    have hW₂ := welfare_cash_conserved m B M y
    by_cases h : u₁ m B y ≤ u₁ m A M
    · linarith [hReverse h]
    · linarith [lt_of_not_ge h]
  obtain ⟨hy0,hyM⟩ := hF
  have hOwn : own₁ m A ≤ own₁ m B := by unfold u₁ at hE₁; linarith
  obtain ⟨hd₁,hd₂⟩ := hA
  by_cases hEq : own₁ m A = own₁ m B
  · have hOb : deficit₁ m B = D := by unfold deficit₁ at *; linarith
    have hOc : deficit₂ m B ≤ -D := by unfold deficit₂ at *; linarith
    linarith [hTie B ⟨hOb,hOc⟩]
  · have hD₁ : deficit₁ m B < D := by unfold deficit₁ at *; linarith [lt_of_le_of_ne hOwn hEq]
    have hS : Surplus m B := by unfold Surplus deficit₁ deficit₂ at *; linarith
    have hD₂ : D ≤ deficit₂ m B := by
      by_contra! hTmp
      exact (not_lt_of_ge (hmin B hS)) (max_lt (hM.trans_lt hBelow) (max_lt hD₁ hTmp))
    unfold deficit₂ u₂ at *
    linarith

theorem below_oriented (m : Market G) (D : ℝ) (A : Finset G)
    (hmin : GloballyLower m D) (hA : OrientedMinimizer m D A) :
    ∃ B, ∀ M, 0 ≤ M → M < D → EFM m B M M ∧ IntegralPO m B M M ∧
      (∀ g ∈ Bᶜ, 0 < m.v₁ g → worth m.v₁ (Bᶜ.erase g) ≤ u₁ m B M) := by
  obtain ⟨B,hB,hTie⟩ := oriented_tiebreak m D A hA
  exact ⟨B,fun M hM hD => ⟨endpoint_efm m D B M hM hD hmin hB,
    endpoint_integral_po m D B M hM hD hmin hB hTie,
    (endpoint_positive_removals m D B M hM hD hmin hB).1⟩⟩

end
end OneMoney

#print axioms OneMoney.oriented_tiebreak
#print axioms OneMoney.positive_item_ge_threshold
#print axioms OneMoney.endpoint_integral_po
#print axioms OneMoney.below_oriented
