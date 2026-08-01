import Mathlib

/-!
# Inertia from a congruence certificate

For a real symmetric matrix `A` (indexed by `n`), Mathlib provides eigenvalues
`hA.eigenvalues : n → ℝ` (spectral theorem). We prove the half of Sylvester's law of inertia
needed to read the inertia off an exact certificate:

* if `Pᵀ A P = diagonal d` for any real matrix `P` (no invertibility needed), then `A` has at
  least as many positive eigenvalues as `d` has positive entries, and at least as many negative
  eigenvalues as `d` has negative entries (`card_pos_le`, `card_neg_le`);
* hence, if moreover `d` has no zero entry and as many entries as `A` has rows, the inertia of
  `A` equals the sign count of `d` (`inertia_of_congruence`);
* with an inverse `Q` of `P` the same holds with zero entries allowed (`inertia_of_congruence'`).

Eigenvalues are counted with multiplicity: `Fintype.card {i // 0 < hA.eigenvalues i}` is the
number of indices `i` of the eigenvalue family whose eigenvalue is positive.
-/

open Matrix

namespace Inertia

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `xᵀ A x = ∑ λᵢ yᵢ²` with `y = Uᵀ x`, `U` the eigenvector matrix. -/
theorem quad_eigen {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      ∑ i, hA.eigenvalues i * ((star (hA.eigenvectorUnitary : Matrix n n ℝ)) *ᵥ x) i ^ 2 := by
  set U : Matrix n n ℝ := ↑hA.eigenvectorUnitary
  have hspec : A = U * diagonal hA.eigenvalues * star U := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    exact h
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  set y := star U *ᵥ x
  calc x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (U *ᵥ (diagonal hA.eigenvalues *ᵥ y)) := by
        conv_lhs => rw [hspec]
        simp only [y, mulVec_mulVec, Matrix.mul_assoc]
    _ = y ⬝ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ← hstar]
    _ = ∑ i, hA.eigenvalues i * y i ^ 2 := by
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq n] [DecidableEq m] in
/-- `(Pz)ᵀ A (Pz) = zᵀ (Pᵀ A P) z`. -/
theorem quad_congr (A : Matrix n n ℝ) (P : Matrix n m ℝ) (z : m → ℝ) :
    (P *ᵥ z) ⬝ᵥ (A *ᵥ (P *ᵥ z)) = z ⬝ᵥ ((Pᵀ * A * P) *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]

/-- Extension by zero from a subtype, as a linear map. -/
def extend (S : m → Prop) [DecidablePred S] : ({j // S j} → ℝ) →ₗ[ℝ] (m → ℝ) where
  toFun c j := if h : S j then c ⟨j, h⟩ else 0
  map_add' c c' := by ext j; by_cases h : S j <;> simp [h]
  map_smul' a c := by ext j; by_cases h : S j <;> simp [h]

/-- **Signed lower bound.** If `Pᵀ A P = diagonal d`, then for every real `ε` the number of `j`
with `ε dⱼ > 0` is at most the number of eigenvalues `λ` of `A` with `ε λ > 0`. -/
theorem card_signed_le {A : Matrix n n ℝ} (hA : A.IsHermitian) (P : Matrix n m ℝ) (d : m → ℝ)
    (hD : Pᵀ * A * P = diagonal d) (ε : ℝ) :
    Fintype.card {j // 0 < ε * d j} ≤ Fintype.card {i // 0 < ε * hA.eigenvalues i} := by
  set U : Matrix n n ℝ := ↑hA.eigenvectorUnitary
  let S : m → Prop := fun j => 0 < ε * d j
  let T : n → Prop := fun i => 0 < ε * hA.eigenvalues i
  let f : ({j // S j} → ℝ) →ₗ[ℝ] ({i // T i} → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : {i // T i} → n) ∘ₗ
      (Matrix.mulVecLin (star U * P)) ∘ₗ extend S
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    set z := extend S c
    set x := P *ᵥ z
    have hy : ∀ i, T i → (star U *ᵥ x) i = 0 := by
      intro i hi
      have := congrFun hc ⟨i, hi⟩
      simpa [f, x, z, LinearMap.funLeft, Matrix.mulVecLin_apply, mulVec_mulVec] using this
    -- ε · (quadratic form) is ≤ 0 by the eigenvalue side
    have hle : ε * (x ⬝ᵥ (A *ᵥ x)) ≤ 0 := by
      rw [quad_eigen hA x, Finset.mul_sum]
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : T i
      · rw [hy i hi]; simp
      · have : ε * hA.eigenvalues i ≤ 0 := not_lt.mp hi
        have := mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg ((star U *ᵥ x) i))
        linarith [show ε * (hA.eigenvalues i * (star U *ᵥ x) i ^ 2) =
          ε * hA.eigenvalues i * (star U *ᵥ x) i ^ 2 by ring]
    -- and it equals ∑ ε dⱼ cⱼ² on the certificate side
    have hq : ε * (x ⬝ᵥ (A *ᵥ x)) = ∑ j, ε * d j * z j ^ 2 := by
      rw [quad_congr, hD]
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    by_contra hne
    obtain ⟨j0, hj0⟩ : ∃ j0, c j0 ≠ 0 := Function.ne_iff.mp hne
    have hpos : 0 < ∑ j, ε * d j * z j ^ 2 := by
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : S j
        · exact mul_nonneg (le_of_lt hj) (sq_nonneg _)
        · simp [z, extend, hj]
      · refine ⟨j0.1, Finset.mem_univ _, ?_⟩
        have hz : z j0.1 = c j0 := by simp [z, extend, j0.2]
        rw [hz]
        exact mul_pos j0.2 (by positivity)
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem card_pos_le {A : Matrix n n ℝ} (hA : A.IsHermitian) (P : Matrix n m ℝ) (d : m → ℝ)
    (hD : Pᵀ * A * P = diagonal d) :
    Fintype.card {j // 0 < d j} ≤ Fintype.card {i // 0 < hA.eigenvalues i} := by
  simpa using card_signed_le hA P d hD 1

theorem card_neg_le {A : Matrix n n ℝ} (hA : A.IsHermitian) (P : Matrix n m ℝ) (d : m → ℝ)
    (hD : Pᵀ * A * P = diagonal d) :
    Fintype.card {j // d j < 0} ≤ Fintype.card {i // hA.eigenvalues i < 0} := by
  have h := card_signed_le hA P d hD (-1)
  simp only [neg_one_mul, Left.neg_pos_iff] at h
  exact h

/-- Every index has a positive, negative or zero value. -/
theorem card_trichotomy {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    Fintype.card {i // 0 < f i} + Fintype.card {i // f i < 0} + Fintype.card {i // f i = 0} =
      Fintype.card ι := by
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (f i) 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- **Inertia from a nondegenerate congruence certificate.** If `Pᵀ A P = diagonal d`, where `d`
has no zero entry and as many entries as `A` has rows, then `A` has exactly as many positive and
negative eigenvalues as `d` has positive and negative entries, and no zero eigenvalue. -/
theorem inertia_of_congruence {A : Matrix n n ℝ} (hA : A.IsHermitian) (P : Matrix n m ℝ)
    (d : m → ℝ) (hD : Pᵀ * A * P = diagonal d) (hcard : Fintype.card m = Fintype.card n)
    (hd : ∀ j, d j ≠ 0) :
    Fintype.card {i // 0 < hA.eigenvalues i} = Fintype.card {j // 0 < d j} ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = Fintype.card {j // d j < 0} := by
  have h1 := card_pos_le hA P d hD
  have h2 := card_neg_le hA P d hD
  have t1 := card_trichotomy hA.eigenvalues
  have t2 := card_trichotomy d
  have hz : Fintype.card {j // d j = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]; exact ⟨fun j => hd j.1 j.2⟩
  omega

/-- **Inertia from an invertible congruence certificate** (zero entries allowed). -/
theorem inertia_of_congruence' {A : Matrix n n ℝ} (hA : A.IsHermitian) (P : Matrix n m ℝ)
    (Q : Matrix m n ℝ) (d : m → ℝ) (hD : Pᵀ * A * P = diagonal d) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) :
    Fintype.card {i // 0 < hA.eigenvalues i} = Fintype.card {j // 0 < d j} ∧
    Fintype.card {i // hA.eigenvalues i = 0} = Fintype.card {j // d j = 0} ∧
    Fintype.card {i // hA.eigenvalues i < 0} = Fintype.card {j // d j < 0} := by
  have h1 := card_pos_le hA P d hD
  have h2 := card_neg_le hA P d hD
  have t1 := card_trichotomy hA.eigenvalues
  have t2 := card_trichotomy d
  -- the two index types have the same size
  have c1 : Fintype.card n ≤ Fintype.card m := by
    have := rank_mul_le_left P Q
    rw [hPQ, rank_one] at this
    exact this.trans (rank_le_card_width P)
  have c2 : Fintype.card m ≤ Fintype.card n := by
    have := rank_mul_le_left Q P
    rw [hQP, rank_one] at this
    exact this.trans (rank_le_card_width Q)
  -- the ranks of `A` and `diagonal d` agree
  have hA' : A = Qᵀ * diagonal d * Q := by
    rw [← hD]
    have : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
    calc A = (Qᵀ * Pᵀ) * A * (P * Q) := by rw [this, hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * A * P) * Q := by simp only [Matrix.mul_assoc]
  have r1 : A.rank ≤ (diagonal d).rank := by
    rw [hA']; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have r2 : (diagonal d).rank ≤ A.rank := by
    rw [← hD]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [hA.rank_eq_card_non_zero_eigs, rank_diagonal] at r1 r2
  have nz1 : Fintype.card {i // hA.eigenvalues i ≠ 0} =
      Fintype.card {i // 0 < hA.eigenvalues i} + Fintype.card {i // hA.eigenvalues i < 0} := by
    have := card_trichotomy hA.eigenvalues
    have := Fintype.card_subtype_compl (fun i => hA.eigenvalues i = 0)
    simp only [Fintype.card_subtype_compl] at *
    omega
  have nz2 : Fintype.card {j // d j ≠ 0} =
      Fintype.card {j // 0 < d j} + Fintype.card {j // d j < 0} := by
    have := card_trichotomy d
    have := Fintype.card_subtype_compl (fun j => d j = 0)
    simp only [Fintype.card_subtype_compl] at *
    omega
  omega

end Inertia
