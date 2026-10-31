import DistanceLeximin.Leximin

/-!
# Lemma `lem:overlap`: a bound for all games

For a convex set `K` of nonnegative vectors with total `T`, a maximin point `x` and a
minimax point `z` satisfy `O(x,z) = Σ min(xᵢ,zᵢ) ≥ T/(n-1)`, hence
`‖x - z‖₁ ≤ (2 - 2/(n-1)) T`.
-/

namespace LexCore

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x` maximizes the smallest coordinate over `K`. -/
def IsMaximin (K : Set (ι → ℚ)) (x : ι → ℚ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ∃ i, ∀ j, y i ≤ x j

/-- `z` minimizes the largest coordinate over `K`. -/
def IsMinimax (K : Set (ι → ℚ)) (z : ι → ℚ) : Prop :=
  z ∈ K ∧ ∀ y ∈ K, ∃ i, ∀ j, z j ≤ y i

/-- Some coordinate where a maximin point `x` is smallest does not increase towards any
other point `w` of the convex set. -/
lemma exists_argmin_not_increase {K : Set (ι → ℚ)} (hK : Convex ℚ K) {x w : ι → ℚ}
    (hx : IsMaximin K x) (hw : w ∈ K) [Nonempty ι] :
    ∃ i, (∀ j, x i ≤ x j) ∧ w i ≤ x i := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ x univ_nonempty
  set a := x i0
  by_contra hcon
  push Not at hcon
  -- every coordinate at level `a` strictly increases towards `w`
  have hup : ∀ i, x i = a → a < w i := by
    intro i hi
    have := hcon i (fun j => by rw [hi]; exact hi0 j (mem_univ _))
    linarith
  set εf : ι → ℚ := fun j => if x j = a then 1 else (x j - a) / (2 * (|x j - w j| + 1))
  have hεf : ∀ j, 0 < εf j := by
    intro j
    simp only [εf]
    split_ifs with h
    · norm_num
    · have : a < x j := lt_of_le_of_ne (hi0 j (mem_univ _)) (Ne.symm h)
      apply div_pos (by linarith); positivity
  set ε := min 1 (univ.inf' univ_nonempty εf)
  have hε0 : 0 < ε := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun j _ => hεf j)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεj : ∀ j, ε ≤ εf j := fun j => (min_le_right _ _).trans (Finset.inf'_le _ (mem_univ j))
  set y : ι → ℚ := fun j => (1 - ε) * x j + ε * w j
  have hy : y ∈ K := by
    have := hK hx.1 hw (by linarith : (0 : ℚ) ≤ 1 - ε) hε0.le (by ring)
    convert this using 1
    funext j; simp [y, smul_eq_mul]
  have hya : ∀ j, a < y j := by
    intro j
    simp only [y]
    by_cases h : x j = a
    · have := hup j h
      rw [h]; nlinarith
    · have hxa : a < x j := lt_of_le_of_ne (hi0 j (mem_univ _)) (Ne.symm h)
      have hb := hεj j
      simp only [εf, h, if_false] at hb
      have habs : x j - w j ≤ |x j - w j| := le_abs_self _
      have hpos : 0 < 2 * (|x j - w j| + 1) := by positivity
      have hεb : ε * (2 * (|x j - w j| + 1)) ≤ x j - a := by
        rwa [le_div_iff₀ hpos] at hb
      nlinarith [abs_nonneg (x j - w j)]
  obtain ⟨i, hi⟩ := hx.2 y hy
  have := hi i0
  have := hya i
  linarith

/-- **Lemma `lem:overlap`.** -/
theorem overlap_bound {K : Set (ι → ℚ)} (hK : Convex ℚ K) {T : ℚ}
    (hΔ : ∀ y ∈ K, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = T) (hn : 2 ≤ Fintype.card ι)
    {x z : ι → ℚ} (hx : IsMaximin K x) (hz : IsMinimax K z) :
    T ≤ (Fintype.card ι - 1) * ∑ i, min (x i) (z i) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hx0, hxT⟩ := hΔ x hx.1
  obtain ⟨hz0, hzT⟩ := hΔ z hz.1
  have hn' : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
  -- an index where `x` is smallest and `z ≤ x`
  obtain ⟨i, hix, hiz⟩ := exists_argmin_not_increase hK hx hz.1
  -- an index where `z` is largest and `x ≥ z` (apply the same lemma to `-K`)
  have hKn : Convex ℚ ((fun y => -y) '' K) := hK.linear_image (-LinearMap.id)
  have hxn : IsMaximin ((fun y => -y) '' K) (-z) := by
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hz.2 y hy
    exact ⟨i, fun j => by simp only [Pi.neg_apply, neg_le_neg_iff]; exact hi j⟩
  obtain ⟨j, hjz, hjx⟩ := exists_argmin_not_increase hKn hxn ⟨x, hx.1, rfl⟩
  simp only [Pi.neg_apply, neg_le_neg_iff] at hjz hjx
  set M := z j
  have hzM : ∀ k, z k ≤ M := hjz
  have hO0 : ∀ k, 0 ≤ min (x k) (z k) := fun k => le_min (hx0 k) (hz0 k)
  by_cases hij : i = j
  · -- then `x ≥ M ≥ z` everywhere, so `O(x,z) = T`
    subst hij
    have hall : ∀ k, min (x k) (z k) = z k := fun k =>
      min_eq_right ((hzM k).trans (hjx.trans (hix k)))
    simp only [hall, hzT]
    have hT0 : 0 ≤ T := hzT ▸ Finset.sum_nonneg fun k _ => hz0 k
    nlinarith
  · have hO : z i + M ≤ ∑ k, min (x k) (z k) := by
      have h2 : ∑ k ∈ ({i, j} : Finset ι), min (x k) (z k) ≤ ∑ k, min (x k) (z k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hO0 k
      rw [Finset.sum_pair hij, min_eq_right hiz, min_eq_right hjx] at h2
      exact h2
    have hTle : T ≤ z i + (Fintype.card ι - 1) * M := by
      rw [← hzT, ← Finset.add_sum_erase _ _ (mem_univ i)]
      have := Finset.sum_le_card_nsmul (univ.erase i) z M fun k _ => hzM k
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, nsmul_eq_mul] at this
      have hc : ((Fintype.card ι - 1 : ℕ) : ℚ) = Fintype.card ι - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc] at this
      linarith
    have hzi := hz0 i
    nlinarith

/-- `‖x - z‖₁ = 2T - 2 O(x,z)` for vectors with total `T`. -/
lemma l1dist_eq_overlap {x z : ι → ℚ} {T : ℚ} (hx : ∑ i, x i = T) (hz : ∑ i, z i = T) :
    l1dist x z = 2 * T - 2 * ∑ i, min (x i) (z i) := by
  have : ∀ i, |x i - z i| = x i + z i - 2 * min (x i) (z i) := by
    intro i
    rcases le_total (x i) (z i) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  rw [l1dist, Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hx, hz, ← Finset.mul_sum]
  ring

/-- **Corollary.** `‖x - z‖₁ / T ≤ 2 - 2/(n-1)` for a maximin point `x` and a minimax
point `z` of a convex `K ⊆ Δ_T`, `T > 0`, `n ≥ 2`. -/
theorem rho_le {K : Set (ι → ℚ)} (hK : Convex ℚ K) {T : ℚ} (hT : 0 < T)
    (hΔ : ∀ y ∈ K, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = T) (hn : 2 ≤ Fintype.card ι)
    {x z : ι → ℚ} (hx : IsMaximin K x) (hz : IsMinimax K z) :
    l1dist x z / T ≤ 2 - 2 / (Fintype.card ι - 1) := by
  have hO := overlap_bound hK hΔ hn hx hz
  rw [l1dist_eq_overlap (hΔ x hx.1).2 (hΔ z hz.1).2]
  have hn' : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn1 : (0 : ℚ) < Fintype.card ι - 1 := by linarith
  rw [div_le_iff₀ hT]
  have : 2 / ((Fintype.card ι : ℚ) - 1) * T ≤ 2 * ∑ i, min (x i) (z i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1]; linarith
  linarith

/-- A leximin point is a maximin point. -/
lemma IsLeximin.isMaximin [Nonempty ι] {K : Set (ι → ℚ)} {x : ι → ℚ} (hx : IsLeximin K x) :
    IsMaximin K x := by
  refine ⟨hx.1, fun y hy => ?_⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ y univ_nonempty
  exact ⟨i0, fun j => hx.min_ge hy (fun i => hi0 i (mem_univ _)) j⟩

end LexCore
