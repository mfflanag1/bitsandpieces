import DistanceLeximin.Leximin

/-!
# The five- and six-player witnesses (Proposition `prop:lower56`)

Players are numbered `0, …, n-1` (the paper numbers the five players `1, …, 5`
and the six players `0, …, 5`).
-/

namespace LexCore.Distance56

open Finset LexCore

/-! ## (a) Five players -/

/-- `g = (1,0,0,1,2)`. -/
def g5 : Fin 5 → ℚ := ![1, 0, 0, 1, 2]
/-- `h = (0,1,3,0,0)`. -/
def h5 : Fin 5 → ℚ := ![0, 1, 3, 0, 0]
/-- Generators of the five-player game `v = min(g, h)`. -/
def u5 : Fin 2 → Fin 5 → ℚ := ![g5, h5]
/-- The five-player game. -/
def v5 : Finset (Fin 5) → ℚ := minGame u5

/-- The claimed leximin allocation `(1/2, 1/2, 5/4, 1/2, 5/4)`. -/
def x5 : Fin 5 → ℚ := ![1/2, 1/2, 5/4, 1/2, 5/4]
/-- The claimed leximax allocation `(1, 0, 1, 1, 1)`. -/
def z5 : Fin 5 → ℚ := ![1, 0, 1, 1, 1]

lemma u5_total : ∀ j, ∑ i, u5 j i = 4 := by decide +kernel
lemma u5_nonneg : ∀ j i, 0 ≤ u5 j i := by decide +kernel
lemma u5_zero : ∀ i, ∃ j, u5 j i = 0 := by decide +kernel

theorem v5_total : v5 univ = 4 := minGame_univ u5 u5_total
theorem v5_exact : IsExact v5 := minGame_exact u5 u5_total
theorem v5_singleton (i : Fin 5) : v5 {i} = 0 := minGame_singleton u5 u5_nonneg u5_zero i

theorem x5_mem : x5 ∈ core v5 := by
  rw [v5, mem_core_minGame_iff, minGame_univ u5 u5_total]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem z5_mem : z5 ∈ core v5 := by
  rw [v5, mem_core_minGame_iff, minGame_univ u5 u5_total]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Linear consequences of core membership used in the proof. -/
lemma core5_facts {y : Fin 5 → ℚ} (hy : y ∈ core v5) :
    (∀ i, 0 ≤ y i) ∧ y 0 + y 1 = 1 ∧ y 1 + y 3 = 1 ∧ y 0 + y 1 + y 2 + y 3 + y 4 = 4 := by
  have hnn := core_nonneg u5 u5_nonneg hy
  have ht : ∑ i, y i = 4 := by rw [hy.1, v5, minGame_univ u5 u5_total]
  rw [Fin.sum_univ_five] at ht
  have h1 := core_ge u5 hy {0, 1} 1 (by decide +kernel)
  have h2 := core_ge u5 hy {2, 3, 4} 3 (by decide +kernel)
  have h3 := core_ge u5 hy {1, 3} 1 (by decide +kernel)
  have h4 := core_ge u5 hy {0, 2, 4} 3 (by decide +kernel)
  simp [Finset.sum_insert] at h1 h2 h3 h4
  refine ⟨hnn, by linarith, by linarith, by linarith⟩

theorem x5_leximin : IsLeximin (core v5) x5 := by
  refine ⟨x5_mem, fun y hy hne e => ?_⟩
  obtain ⟨hnn, h01, h13, ht⟩ := core5_facts hy
  have hx5 : ∀ i, (1:ℚ)/2 ≤ x5 i := by decide +kernel
  by_cases hA : ∃ i, y i < 1/2
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : y i0 < 1/2 := lt_of_le_of_lt (hi0 i1 (mem_univ _)) hi1
    apply lexLt_sortedUp_of_threshold e x5 y (y i0)
    · intro i hi; have := hx5 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hx5 i; linarith
    · exact le_rfl
    · have := hx5 i0; linarith
  · push Not at hA
    have h0 := hA 0; have h1 := hA 1; have h3 := hA 3; have h2 := hA 2; have h4 := hA 4
    have e0 : y 0 = 1/2 := by linarith
    have e1 : y 1 = 1/2 := by linarith
    have e3 : y 3 = 1/2 := by linarith
    have h24 : y 2 + y 4 = 5/2 := by linarith
    have hy2 : y 2 ≠ 5/4 := by
      intro h; apply hne; funext i
      fin_cases i <;> simp [x5] <;> linarith
    -- the smaller of y 2, y 4 is below 5/4
    have key : ∀ j : Fin 5, (j = 2 ∨ j = 4) → y j ≤ y 2 → y j ≤ y 4 →
        LexLt (sortedUp e y) (sortedUp e x5) := by
      intro j hj hj2 hj4
      have hjlt : y j < 5/4 := by
        rcases hj with rfl | rfl
        · rcases lt_or_gt_of_ne hy2 with h | h
          · exact h
          · linarith
        · rcases lt_or_gt_of_ne hy2 with h | h
          · linarith
          · linarith
      have hjge : (1:ℚ)/2 ≤ y j := hA j
      apply lexLt_sortedUp_of_threshold e x5 y (y j)
      · intro i hi; fin_cases i <;> simp [x5] at hi ⊢ <;> linarith
      · intro i hi; fin_cases i <;> simp [x5] at hi ⊢ <;> linarith
      · intro i hi; fin_cases i <;> simp [x5] at hi ⊢ <;> linarith
      · exact le_rfl
      · rcases hj with rfl | rfl <;> simp [x5] <;> linarith
    rcases le_total (y 2) (y 4) with h | h
    · exact key 2 (Or.inl rfl) le_rfl h
    · exact key 4 (Or.inr rfl) h le_rfl

theorem z5_leximax : IsLeximax (core v5) z5 := by
  refine ⟨z5_mem, fun y hy hne e => ?_⟩
  obtain ⟨hnn, h01, h13, ht⟩ := core5_facts hy
  have hz5 : ∀ i, z5 i ≤ 1 := by decide +kernel
  by_cases hA : ∃ i, 1 < y i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : 1 < y i0 := lt_of_lt_of_le hi1 (hi0 i1 (mem_univ _))
    apply lexLt_sortedDown_of_threshold e z5 y (y i0)
    · intro i hi; have := hz5 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hz5 i; linarith
    · exact le_rfl
    · have := hz5 i0; linarith
  · exfalso
    push Not at hA
    have h0 := hA 0; have h2 := hA 2; have h4 := hA 4
    apply hne; funext i
    fin_cases i <;> simp [z5] <;> linarith [hnn 1]

theorem dist5 : l1dist x5 z5 = 2 := by
  simp [l1dist, Fin.sum_univ_five, x5, z5, abs_of_nonneg]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- `ρ(v) = ‖x - z‖₁ / T = 1/2` for the five-player game. -/
theorem rho5 : l1dist x5 z5 / v5 univ = 1/2 := by
  rw [dist5, v5_total]; norm_num

/-! ## (b) Six players -/

/-- `g = (4,1,1,0,0,0)`. -/
def g6 : Fin 6 → ℚ := ![4, 1, 1, 0, 0, 0]
/-- `h = (0,0,0,2,2,2)`. -/
def h6 : Fin 6 → ℚ := ![0, 0, 0, 2, 2, 2]
def u6 : Fin 2 → Fin 6 → ℚ := ![g6, h6]
/-- The six-player game. -/
def v6 : Finset (Fin 6) → ℚ := minGame u6

/-- The claimed leximin allocation `(8/3, 2/3, 2/3, 2/3, 2/3, 2/3)`. -/
def x6 : Fin 6 → ℚ := ![8/3, 2/3, 2/3, 2/3, 2/3, 2/3]
/-- The claimed leximax allocation `(4/3, 1/3, 1/3, 4/3, 4/3, 4/3)`. -/
def z6 : Fin 6 → ℚ := ![4/3, 1/3, 1/3, 4/3, 4/3, 4/3]

lemma u6_total : ∀ j, ∑ i, u6 j i = 6 := by decide +kernel
lemma u6_nonneg : ∀ j i, 0 ≤ u6 j i := by decide +kernel
lemma u6_zero : ∀ i, ∃ j, u6 j i = 0 := by decide +kernel

theorem v6_total : v6 univ = 6 := minGame_univ u6 u6_total
theorem v6_exact : IsExact v6 := minGame_exact u6 u6_total
theorem v6_singleton (i : Fin 6) : v6 {i} = 0 := minGame_singleton u6 u6_nonneg u6_zero i

theorem x6_mem : x6 ∈ core v6 := by
  rw [v6, mem_core_minGame_iff, minGame_univ u6 u6_total]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem z6_mem : z6 ∈ core v6 := by
  rw [v6, mem_core_minGame_iff, minGame_univ u6 u6_total]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The caps `y₁ + y₂ + y_b ≤ 2` (`b = 3,4,5`) and efficiency. -/
lemma core6_facts {y : Fin 6 → ℚ} (hy : y ∈ core v6) :
    (∀ i, 0 ≤ y i) ∧ y 1 + y 2 + y 3 ≤ 2 ∧ y 1 + y 2 + y 4 ≤ 2 ∧ y 1 + y 2 + y 5 ≤ 2 ∧
      y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 6 := by
  have hnn := core_nonneg u6 u6_nonneg hy
  have ht : ∑ i, y i = 6 := by rw [hy.1, v6, minGame_univ u6 u6_total]
  rw [Fin.sum_univ_six] at ht
  have h3 := core_ge u6 hy {0, 4, 5} 4 (by decide +kernel)
  have h4 := core_ge u6 hy {0, 3, 5} 4 (by decide +kernel)
  have h5 := core_ge u6 hy {0, 3, 4} 4 (by decide +kernel)
  simp [Finset.sum_insert] at h3 h4 h5
  refine ⟨hnn, by linarith, by linarith, by linarith, by linarith⟩

theorem x6_leximin : IsLeximin (core v6) x6 := by
  refine ⟨x6_mem, fun y hy hne e => ?_⟩
  obtain ⟨hnn, c3, c4, c5, ht⟩ := core6_facts hy
  have hx6 : ∀ i, (2:ℚ)/3 ≤ x6 i := by decide +kernel
  by_cases hA : ∃ i, y i < 2/3
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : y i0 < 2/3 := lt_of_le_of_lt (hi0 i1 (mem_univ _)) hi1
    apply lexLt_sortedUp_of_threshold e x6 y (y i0)
    · intro i hi; have := hx6 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hx6 i; linarith
    · exact le_rfl
    · have := hx6 i0; linarith
  · exfalso
    push Not at hA
    have h1 := hA 1; have h2 := hA 2; have h3 := hA 3; have h4 := hA 4; have h5 := hA 5
    apply hne; funext i
    fin_cases i <;> simp [x6] <;> linarith

theorem z6_leximax : IsLeximax (core v6) z6 := by
  refine ⟨z6_mem, fun y hy hne e => ?_⟩
  obtain ⟨hnn, c3, c4, c5, ht⟩ := core6_facts hy
  have hz6 : ∀ i, z6 i ≤ 4/3 := by decide +kernel
  by_cases hA : ∃ i, 4/3 < y i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : 4/3 < y i0 := lt_of_lt_of_le hi1 (hi0 i1 (mem_univ _))
    apply lexLt_sortedDown_of_threshold e z6 y (y i0)
    · intro i hi; have := hz6 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hz6 i; linarith
    · exact le_rfl
    · have := hz6 i0; linarith
  · push Not at hA
    have h0 := hA 0; have h3 := hA 3; have h4 := hA 4; have h5 := hA 5
    have e0 : y 0 = 4/3 := by linarith
    have e3 : y 3 = 4/3 := by linarith
    have e4 : y 4 = 4/3 := by linarith
    have e5 : y 5 = 4/3 := by linarith
    have h12 : y 1 + y 2 = 2/3 := by linarith
    have hy1 : y 1 ≠ 1/3 := by
      intro h; apply hne; funext i
      fin_cases i <;> simp [z6] <;> linarith
    have key : ∀ j : Fin 6, (j = 1 ∨ j = 2) → y 1 ≤ y j → y 2 ≤ y j →
        LexLt (sortedDown e z6) (sortedDown e y) := by
      intro j hj hj1 hj2
      have hjgt : 1/3 < y j := by
        rcases lt_or_gt_of_ne hy1 with h | h
        · linarith
        · linarith
      have hjle : y j ≤ 2/3 := by
        rcases hj with rfl | rfl <;> linarith [hnn 1, hnn 2]
      apply lexLt_sortedDown_of_threshold e z6 y (y j)
      · intro i hi; fin_cases i <;> simp [z6] at hi ⊢ <;> linarith
      · intro i hi; fin_cases i <;> simp [z6] at hi ⊢ <;> linarith
      · intro i hi; fin_cases i <;> simp [z6] at hi ⊢ <;> linarith
      · exact le_rfl
      · rcases hj with rfl | rfl <;> simp [z6] <;> linarith
    rcases le_total (y 1) (y 2) with h | h
    · exact key 2 (Or.inr rfl) h le_rfl
    · exact key 1 (Or.inl rfl) le_rfl h

theorem dist6 : l1dist x6 z6 = 4 := by
  simp [l1dist, Fin.sum_univ_six, x6, z6]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- `ρ(v) = 2/3` for the six-player game. -/
theorem rho6 : l1dist x6 z6 / v6 univ = 2/3 := by
  rw [dist6, v6_total]; norm_num

end LexCore.Distance56
