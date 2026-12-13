import Tail
import Mathlib.Data.Finset.Sort

open scoped BigOperators
namespace EarlierGCD

noncomputable def earlierGCDBy (q a : ℕ → ℕ) (I : Set ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range i).filter fun j => j ∈ I ∧
    Compatible (q i) (a i) (q j) (a j) ∧ 1 < Nat.gcd (q i) (q j)).image fun j => Nat.gcd (q i) (q j)

theorem mem_earlierGCDBy {q a : ℕ → ℕ} {I : Set ℕ} {i g : ℕ} :
    g ∈ earlierGCDBy q a I i ↔ ∃ j < i, j ∈ I ∧
      Compatible (q i) (a i) (q j) (a j) ∧ 1 < g ∧ Nat.gcd (q i) (q j) = g := by
  classical
  simp only [earlierGCDBy,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨j,⟨hj,hI,hC,hh⟩,rfl⟩
    exact ⟨j,hj,hI,hC,hh,rfl⟩
  · rintro ⟨j,hj,hI,hC,hh,rfl⟩
    exact ⟨j,⟨hj,hI,hC,hh⟩,rfl⟩

theorem earlierGCDBy_mono (q a : ℕ → ℕ) {I J : Set ℕ} (h : I ⊆ J) (i : ℕ) :
    earlierGCDBy q a I i ⊆ earlierGCDBy q a J i := by
  intro g hg
  obtain ⟨j,hj,hI,hC,hh,hg⟩ := mem_earlierGCDBy.mp hg
  exact mem_earlierGCDBy.mpr ⟨j,hj,h hI,hC,hh,hg⟩

/-- Apply the checked prefix inequality to an arbitrary finite indexed
subfamily by a monotone reindexing. -/
theorem finite_rows_bound (q a : ℕ → ℕ) (I : Set ℕ) (T : Finset ℕ) (X K : ℕ)
    (hX : 0 < X) (hq : ∀ j, 0 < q j) (hT : (↑T : Set ℕ) ⊆ I)
    (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    ((deletedBy q a (↑T : Set ℕ) X).card : ℝ) / X ≤ (2*(K : ℝ)+2)*rowsFraction q a T := by
  classical
  let N := T.card
  let e := T.orderEmbOfFin (show T.card = N from rfl)
  let Q := fun i => if hi : i < N then q (e ⟨i,hi⟩) else 1
  let A := fun i => if hi : i < N then a (e ⟨i,hi⟩) else 0
  have hQ (i : ℕ) (hi : i < N) : Q i = q (e ⟨i,hi⟩) := dif_pos hi
  have hA (i : ℕ) (hi : i < N) : A i = a (e ⟨i,hi⟩) := dif_pos hi
  have hQp : ∀ i, 0 < Q i := by
    intro i
    dsimp [Q]
    split
    · apply hq
    · decide
  have heT (i : Fin N) : e i ∈ T := T.orderEmbOfFin_mem rfl i
  have hSurj {i : ℕ} (hi : i ∈ T) : ∃ j : Fin N, e j = i :=
    show i ∈ Set.range e from (T.range_orderEmbOfFin rfl).symm ▸ hi
  have hEarlier : ∀ i < N, (earlierGCD Q A i).card ≤ K := by
    intro i hi
    apply le_trans _ (hK (e ⟨i,hi⟩) (hT (heT ⟨i,hi⟩)))
    apply Finset.card_le_card
    intro d hd
    obtain ⟨j,hji,hc,h1,he⟩ := mem_earlierGCD.mp hd
    have hj := hji.trans hi
    rw [hQ _ hi,hQ _ hj,hA _ hi,hA _ hj] at hc
    rw [hQ _ hi,hQ _ hj] at he
    exact mem_earlierGCDBy.mpr ⟨e ⟨j,hj⟩,e.strictMono hji,hT (heT ⟨j,hj⟩),hc,h1,he⟩
  have hDiv : ∀ i < N, Q i ∣ rowsPeriod q T := by
    intro i hi
    rw [hQ _ hi]
    exact Finset.dvd_prod_of_mem _ (heT ⟨i,hi⟩)
  have hDel : deleted Q A X N = deletedBy q a (↑T : Set ℕ) X := by
    ext n
    simp only [deleted,Finset.mem_filter,Finset.mem_Icc,mem_deletedBy]
    constructor
    · rintro ⟨hn,i,hi,h⟩
      rw [hQ _ hi,hA _ hi] at h
      exact ⟨hn,e ⟨i,hi⟩,heT ⟨i,hi⟩,h⟩
    · rintro ⟨hn,i,hi,h⟩
      obtain ⟨j,hj⟩ := hSurj hi
      refine ⟨hn,j,j.isLt,?_⟩
      rwa [hQ _ j.isLt,hA _ j.isLt,hj]
  have hFoot : footprint Q A (rowsPeriod q T) N = slice (rowsPeriod q T) (rowsEvent q a T) := by
    ext n
    simp only [mem_footprint,mem_slice,rowsEvent]
    constructor
    · rintro ⟨hn,i,hi,h⟩
      rw [hQ _ hi,hA _ hi] at h
      exact ⟨hn,e ⟨i,hi⟩,heT ⟨i,hi⟩,h⟩
    · rintro ⟨hn,i,hi,h⟩
      obtain ⟨j,hj⟩ := hSurj hi
      refine ⟨hn,j,j.isLt,?_⟩
      rwa [hQ _ j.isLt,hA _ j.isLt,hj]
  have hBound := (finite_periodic_bounds Q A X N K _ hX (rowsPeriod_pos q T hq) hQp hEarlier hDiv).1
  rw [hDel,hFoot] at hBound
  exact hBound

/-- Valid for the actual unbounded family at every finite cutoff. -/
theorem uniform_cutoff_bound (q a : ℕ → ℕ) (I : Set ℕ) (X K : ℕ)
    (hX : 0 < X) (hq : ∀ j, 0 < q j) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    ((deletedBy q a I X).card : ℝ) / X ≤ (2*(K : ℝ)+2)*footSup q a I := by
  obtain ⟨T,hT,hCut⟩ := deletedBy_finite_witness q a I X
  rw [← hCut]
  exact (finite_rows_bound q a I T X K hX hq hT hK).trans
    (mul_le_mul_of_nonneg_left (rowsFraction_le_sup q a I T hT) (by positivity))

/-- Under the actual ordered gcd condition, sufficiently rough classes
delete uniformly little at every positive integer cutoff. -/
theorem uniform_rough_cutoff_small (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ j, 0 < q j) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K)
    (hβ : footSup q a I < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ, 2 ≤ y ∧ ∀ X : ℕ, 0 < X →
      ((deletedBy q a {i ∈ I | Rough y (q i)} X).card : ℝ) / X < ε := by
  let C : ℝ := 2*(K : ℝ)+2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨y,hy,hSmall⟩ := rough_sup_small q a I hq hβ (ε/C) (div_pos hε hC)
  refine ⟨y,hy,?_⟩
  intro X hX
  have hCut := uniform_cutoff_bound q a {i ∈ I | Rough y (q i)} X K hX hq ?_
  · exact hCut.trans_lt (by
      rw [lt_div_iff₀ hC] at hSmall
      simpa [C,mul_comm] using hSmall)
  · intro i hi
    exact (Finset.card_le_card (earlierGCDBy_mono q a (fun _ h => h.1) i)).trans (hK i hi.1)

end EarlierGCD

#print axioms EarlierGCD.finite_rows_bound
#print axioms EarlierGCD.uniform_cutoff_bound
#print axioms EarlierGCD.uniform_rough_cutoff_small
