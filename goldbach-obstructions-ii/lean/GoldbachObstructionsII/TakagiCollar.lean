import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Theorem D1 (Tier-0 Algebraic Core): Takagi Unitary Factorization & Codimension-1 Near-Isometry of `K_off^(p)`

This module formalizes the 100% elementary unitary and spectral core of Theorem D1:
1. **Abstract Unitary Symmetric Block Theorem:** For any unitary complex-symmetric block matrix
   `W = [[w₀₀, cᵀ], [c, M₀]]` (`Wᴴ W = 1`, `Wᵀ = W`), we prove
   `‖w₀₀‖² + ∑ i, ‖c_i‖² = 1` and `M₀ᴴ M₀ = I - (star c) cᵀ`.
2. **Exact Eigenspectrum & Singular Values:** For any `M₀` satisfying `M₀ᴴ M₀ = I - (star c) cᵀ`
   with `‖c‖₂² = 1 - 1/(p-1)²` (where `p ≥ 3`):
   - On the codimension-1 subspace `(star c)ᗮ = {x : ∑ i, c_i x_i = 0}` (dimension `|α| - 1`,
     i.e., `p - 3` when `|α| = p - 2`), `(M₀ᴴ M₀) x = x` (eigenvalue `1`) and `‖M₀ x‖₂ = ‖x‖₂`;
   - On `star c ≠ 0`, `(M₀ᴴ M₀)(star c) = (1/(p-1)²) (star c)` (eigenvalue `1/(p-1)²`) and
     `‖M₀ (star c)‖₂ = (1/(p-1)) ‖star c‖₂`;
   - Scaling `M^(p) = (p/(p-1)) • M₀` gives exact singular values `p/(p-1)` (multiplicity `p - 3`)
     and `p/(p-1)²` (multiplicity `1`).
3. **Codimension-1 Near-Isometry of `K_off^(p) = M^(p) - M_diag^(p)`:**
   For every `x ∈ (star c)ᗮ`,
   `(p/(p-1) - p/(p-1)²) ‖x‖₂ ≤ ‖K_off^(p) x‖₂ ≤ (p/(p-1) + p/(p-1)²) ‖x‖₂`
   and `‖K_off^(p) (star c)‖₂ ≤ (2p/(p-1)²) ‖star c‖₂`.
4. **Concrete Instantiation for the Prime-Collar Pintz–Jacobi Matrix `M^(p)` (`p ≥ 5` prime, `p ∤ N`):**
   We construct the explicit unitary Gauss–Fourier matrix `Ũ`, prove `Ũᴴ Ũ = I`,
   `M^(p) = (p/(p-1)) • (Uᵀ D U)`, `w₀₀ = -1/(p-1)`, `‖M_diag^(p) x‖₂ = (p/(p-1)²) ‖x‖₂`,
   and deduce the complete concrete Theorem D1 for every prime `p ≥ 5` with `p ∤ N`.
-/

open scoped Matrix BigOperators ComplexConjugate Classical

namespace GoldbachObstructionsII.TakagiCollar

/-! ## Section 1: Euclidean `ℓ²` Norm & Abstract Unitary Takagi-Block Identity -/

/-- Squared Euclidean `ℓ²` norm of a finite complex vector `x : α → ℂ`. -/
noncomputable def l2Sq {α : Type*} [Fintype α] (x : α → ℂ) : ℝ :=
  ∑ i : α, ‖x i‖ ^ 2

/-- Euclidean `ℓ²` norm `√(∑ i, ‖x i‖²)` of `x : α → ℂ`. -/
noncomputable def l2Norm {α : Type*} [Fintype α] (x : α → ℂ) : ℝ :=
  Real.sqrt (l2Sq x)

lemma l2Sq_nonneg {α : Type*} [Fintype α] (x : α → ℂ) : 0 ≤ l2Sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {α : Type*} [Fintype α] (x : α → ℂ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

lemma l2Norm_eq_euclidean {α : Type*} [Fintype α] (x : α → ℂ) :
    l2Norm x = ‖WithLp.toLp 2 x‖ := by
  rw [l2Norm, l2Sq, EuclideanSpace.norm_eq]

lemma l2Norm_add_le {α : Type*} [Fintype α] (x y : α → ℂ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  rw [l2Norm_eq_euclidean, l2Norm_eq_euclidean, l2Norm_eq_euclidean]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma l2Norm_sub_le {α : Type*} [Fintype α] (x y : α → ℂ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  rw [l2Norm_eq_euclidean, l2Norm_eq_euclidean, l2Norm_eq_euclidean]
  exact norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma l2Norm_sub_ge {α : Type*} [Fintype α] (x y : α → ℂ) :
    l2Norm x - l2Norm y ≤ l2Norm (x - y) := by
  rw [l2Norm_eq_euclidean, l2Norm_eq_euclidean, l2Norm_eq_euclidean]
  exact norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma l2Sq_mulVec_eq_dot {α : Type*} [Fintype α] (A : Matrix α α ℂ) (x : α → ℂ) :
    ((l2Sq (A.mulVec x) : ℝ) : ℂ) = ∑ j : α, star (x j) * ((Aᴴ * A).mulVec x j) := by
  unfold l2Sq
  push_cast
  have h1 : ∀ i : α, ((‖(A.mulVec x) i‖ : ℂ) ^ 2) =
      star ((A.mulVec x) i) * ((A.mulVec x) i) := fun i => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  simp_rw [h1, Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Rank-1 Hermitian projection matrix `(star c) cᵀ` on `α`. -/
def rankOneProj {α : Type*} (c : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => star (c i) * c j

/-- **Theorem D1 (Unitary Symmetric Block Identity).**
If `W = fromBlocks w₀₀ cᵀ c M₀` is unitary (`Wᴴ * W = 1`), then:
1. `‖w₀₀ () ()‖² + ∑ i, ‖c i ()‖² = 1`, and
2. `M₀ᴴ * M₀ = 1 - (star c) cᵀ`. -/
theorem unitary_sym_block_identities {α : Type*} [Fintype α] [DecidableEq α]
    (w₀₀ : Matrix Unit Unit ℂ) (c : Matrix α Unit ℂ) (M₀ : Matrix α α ℂ)
    (hU : (Matrix.fromBlocks w₀₀ cᵀ c M₀)ᴴ * Matrix.fromBlocks w₀₀ cᵀ c M₀ = 1) :
    ‖w₀₀ () ()‖ ^ 2 + l2Sq (fun i => c i ()) = 1 ∧
      M₀ᴴ * M₀ = 1 - rankOneProj (fun i => c i ()) := by
  have hmul : (Matrix.fromBlocks w₀₀ cᵀ c M₀)ᴴ * Matrix.fromBlocks w₀₀ cᵀ c M₀ =
      Matrix.fromBlocks
        (w₀₀ᴴ * w₀₀ + cᴴ * c) (w₀₀ᴴ * cᵀ + cᴴ * M₀)
        ((cᵀ)ᴴ * w₀₀ + M₀ᴴ * c) ((cᵀ)ᴴ * cᵀ + M₀ᴴ * M₀) := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  rw [hmul, ← Matrix.fromBlocks_one] at hU
  have h11 : w₀₀ᴴ * w₀₀ + cᴴ * c = (1 : Matrix Unit Unit ℂ) := by
    ext u v
    simpa [Matrix.fromBlocks] using congrFun (congrFun hU (Sum.inl u)) (Sum.inl v)
  have h22 : (cᵀ)ᴴ * cᵀ + M₀ᴴ * M₀ = (1 : Matrix α α ℂ) := by
    ext i j
    simpa [Matrix.fromBlocks] using congrFun (congrFun hU (Sum.inr i)) (Sum.inr j)
  constructor
  · have hval := congrFun (congrFun h11 ()) ()
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.add_re, Complex.one_re, Complex.re_sum] at hre
    have hnorm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re (‖z‖ ^ 2)
    simp_rw [hnorm] at hre
    exact hre
  · have hcc : (cᵀ)ᴴ * cᵀ = rankOneProj (fun i => c i ()) := by
      ext i j
      simp [rankOneProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hcc] at h22
    exact eq_sub_of_add_eq' h22

/-! ## Section 2: Exact Spectrum of `I - (star c) cᵀ` & Codimension-1 Near-Isometry -/

/-- The orthogonal hyperplane `(star c)ᗮ = {x : α → ℂ | ∑ i, c i * x i = 0}` as a `ℂ`-submodule. -/
def orthSubspace {α : Type*} [Fintype α] (c : α → ℂ) : Submodule ℂ (α → ℂ) :=
  LinearMap.ker
    ({ toFun := fun x => ∑ i : α, c i * x i
       map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun a x => by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ => by ring } : (α → ℂ) →ₗ[ℂ] ℂ)

/-- If `c ≠ 0`, the orthogonal subspace `(star c)ᗮ` has exact dimension `|α| - 1`. -/
theorem orthSubspace_finrank {α : Type*} [Fintype α] (c : α → ℂ) (hc : c ≠ 0) :
    Module.finrank ℂ (orthSubspace c) = Fintype.card α - 1 := by
  let φ : (α → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ i : α, c i * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    have hex : ∃ i₀ : α, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨fun i => if i = i₀ then z / c i₀ else 0, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]; exact mul_div_cancel₀ z hi₀
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hrt := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrt
  change Module.finrank ℂ (LinearMap.ker φ) = Fintype.card α - 1
  omega

/-- **Theorem D1 (Exact Eigenvalue `1` on `(star c)ᗮ` — Multiplicity `|α| - 1`).** -/
theorem M0_gram_eigen_orth {α : Type*} [Fintype α] [DecidableEq α]
    (M₀ : Matrix α α ℂ) (c : α → ℂ)
    (hproj : M₀ᴴ * M₀ = 1 - rankOneProj c)
    {x : α → ℂ} (hx : x ∈ orthSubspace c) :
    (M₀ᴴ * M₀).mulVec x = x ∧ l2Norm (M₀.mulVec x) = l2Norm x := by
  have hdot : ∑ j : α, c j * x j = 0 := hx
  have heig : (M₀ᴴ * M₀).mulVec x = x := by
    rw [hproj, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hpull : (∑ j : α, star (c i) * c j * x j) = star (c i) * ∑ j : α, c j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hdot, mul_zero, sub_zero]
  refine ⟨heig, ?_⟩
  have hsqC : ((l2Sq (M₀.mulVec x) : ℝ) : ℂ) = ((l2Sq x : ℝ) : ℂ) := by
    rw [l2Sq_mulVec_eq_dot, heig]
    unfold l2Sq
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hsq : l2Sq (M₀.mulVec x) = l2Sq x := Complex.ofReal_injective hsqC
  rw [l2Norm, l2Norm, hsq]

/-- **Theorem D1 (Exact Eigenvalue `1 - ‖c‖₂²` on `star c` — Multiplicity `1`).** -/
theorem M0_gram_eigen_parallel {α : Type*} [Fintype α] [DecidableEq α]
    (M₀ : Matrix α α ℂ) (c : α → ℂ) {r : ℝ}
    (hproj : M₀ᴴ * M₀ = 1 - rankOneProj c)
    (hnorm : l2Sq c = r) (hr : r ≤ 1) :
    (M₀ᴴ * M₀).mulVec (star c) = ((1 - r : ℝ) : ℂ) • (star c) ∧
      l2Norm (M₀.mulVec (star c)) = Real.sqrt (1 - r) * l2Norm (star c) := by
  have hsum_cc : (∑ j : α, c j * star (c j)) = (r : ℂ) := by
    rw [← hnorm, l2Sq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have heig : (M₀ᴴ * M₀).mulVec (star c) = ((1 - r : ℝ) : ℂ) • (star c) := by
    rw [hproj, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rankOneProj, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Pi.star_apply]
    have hpull : (∑ j : α, star (c i) * c j * star (c j)) =
        star (c i) * ∑ j : α, c j * star (c j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hsum_cc]
    push_cast
    ring
  refine ⟨heig, ?_⟩
  have hsqC : ((l2Sq (M₀.mulVec (star c)) : ℝ) : ℂ) = (((1 - r) * l2Sq (star c) : ℝ) : ℂ) := by
    rw [l2Sq_mulVec_eq_dot, heig]
    unfold l2Sq
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    have hsc : star (star (c j)) * star (c j) = ((‖star (c j)‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    calc
      star (star (c j)) * (((1 : ℂ) - (r : ℂ)) * star (c j))
        = ((1 : ℂ) - (r : ℂ)) * (star (star (c j)) * star (c j)) := by ring
      _ = ((1 : ℂ) - (r : ℂ)) * ((‖star (c j)‖ : ℂ) ^ 2) := by rw [hsc]
  have hsq : l2Sq (M₀.mulVec (star c)) = (1 - r) * l2Sq (star c) := Complex.ofReal_injective hsqC
  rw [l2Norm, l2Norm, hsq, Real.sqrt_mul (by linarith)]

/-- **Theorem D1 (Abstract Exact Singular Values & Codimension-1 Near-Isometry).**
Given `M = (p/(p-1)) • M₀`, `M₀ᴴ M₀ = I - (star c) cᵀ`, `‖c‖₂² = 1 - 1/(p-1)²`,
and `K_off = M - M_diag` with `‖M_diag x‖₂ ≤ (p/(p-1)²) ‖x‖₂`, for every `p ≥ 3`:
1. `M` scales every `x ∈ (star c)ᗮ` by the exact singular value `p / (p - 1)`;
2. `M` scales `star c ≠ 0` by the exact singular value `p / (p - 1)²`;
3. `K_off` is a `(1 + O(1/p))`-isometry on the codimension-1 subspace `(star c)ᗮ`,
   and `‖K_off (star c)‖₂ ≤ (2p / (p - 1)²) ‖star c‖₂`. -/
theorem collar_exact_sv_and_near_isometry {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : 3 ≤ p)
    (M₀ M_diag : Matrix α α ℂ) (c : α → ℂ)
    (hproj : M₀ᴴ * M₀ = 1 - rankOneProj c)
    (hnorm : l2Sq c = 1 - 1 / ((p : ℝ) - 1) ^ 2)
    (hdiag : ∀ x : α → ℂ, l2Norm (M_diag.mulVec x) ≤ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x) :
    let M : Matrix α α ℂ := (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • M₀
    let K_off : Matrix α α ℂ := M - M_diag
    c ≠ 0 ∧
    (∀ x ∈ orthSubspace c, l2Norm (M.mulVec x) = ((p : ℝ) / ((p : ℝ) - 1)) * l2Norm x) ∧
    (l2Norm (M.mulVec (star c)) = ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c)) ∧
    (∀ x ∈ orthSubspace c,
      ((p : ℝ) / ((p : ℝ) - 1) - (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x ≤ l2Norm (K_off.mulVec x) ∧
      l2Norm (K_off.mulVec x) ≤ ((p : ℝ) / ((p : ℝ) - 1) + (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x) ∧
    (l2Norm (K_off.mulVec (star c)) ≤ (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c)) := by
  intro M K_off
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hphi_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hscale_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) hphi_pos
  have hscale_mulVec : ∀ x : α → ℂ,
      l2Norm (M.mulVec x) = ((p : ℝ) / ((p : ℝ) - 1)) * l2Norm (M₀.mulVec x) := by
    intro x
    have hsm : M.mulVec x = (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • M₀.mulVec x := by
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [hsm, l2Norm_eq_euclidean, l2Norm_eq_euclidean]
    have hlp : WithLp.toLp 2 ((((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • M₀.mulVec x) =
        (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • WithLp.toLp 2 (M₀.mulVec x) := rfl
    rw [hlp, norm_smul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : l2Sq c = 0 := by simp [l2Sq, hc0]
    rw [h0] at hnorm
    have hgt : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hgt
    linarith
  have hM_orth : ∀ x ∈ orthSubspace c,
      l2Norm (M.mulVec x) = ((p : ℝ) / ((p : ℝ) - 1)) * l2Norm x := by
    intro x hx
    rw [hscale_mulVec, (M0_gram_eigen_orth M₀ c hproj hx).2]
  have hM_par : l2Norm (M.mulVec (star c)) = ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c) := by
    have hr_le : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    have hpar := (M0_gram_eigen_parallel M₀ c hproj hnorm hr_le).2
    rw [hscale_mulVec, hpar]
    have hsqrt : Real.sqrt (1 - (1 - 1 / ((p : ℝ) - 1) ^ 2)) = 1 / ((p : ℝ) - 1) := by
      have hsimp : 1 - (1 - 1 / ((p : ℝ) - 1) ^ 2) = (1 / ((p : ℝ) - 1)) ^ 2 := by
        rw [one_div_pow]; ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    field_simp [hphi_pos.ne']
  refine ⟨hc_ne, hM_orth, hM_par, ?_, ?_⟩
  · intro x hx
    have hsub : K_off.mulVec x = M.mulVec x - M_diag.mulVec x := by
      simp [K_off, Matrix.sub_mulVec]
    rw [hsub]
    have h1 := l2Norm_sub_ge (M.mulVec x) (M_diag.mulVec x)
    have h2 := l2Norm_sub_le (M.mulVec x) (M_diag.mulVec x)
    have hMx := hM_orth x hx
    have hDx := hdiag x
    constructor <;> nlinarith
  · have hsub : K_off.mulVec (star c) = M.mulVec (star c) - M_diag.mulVec (star c) := by
      simp [K_off, Matrix.sub_mulVec]
    rw [hsub]
    have h2 := l2Norm_sub_le (M.mulVec (star c)) (M_diag.mulVec (star c))
    have hDc := hdiag (star c)
    have h2p : (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c) =
        ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c) +
          ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c) := by ring
    linarith

/-! ## Section 3: Concrete Instantiation for the Prime-Collar Pintz–Jacobi Matrix `M^(p)` -/

/-- The `p - 2` non-principal Dirichlet characters modulo a prime `p`. -/
abbrev NonPrin (p : ℕ) := {χ : DirichletCharacter ℂ p // χ ≠ 1}

/-- The standard primitive additive character `a ↦ exp(2πi a / p)` on `ZMod p`. -/
noncomputable def stdAddChar (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p
    ((Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero).pow_eq_one)

lemma stdAddChar_isPrimitive (p : ℕ) [Fact p.Prime] : (stdAddChar p).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)

lemma stdAddChar_star_eq_inv (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    star (stdAddChar p a) = (stdAddChar p)⁻¹ a := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζ : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (p : ℂ)) = (((2 * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmul : star (stdAddChar p a) * stdAddChar p a = 1 := by
    simp only [stdAddChar, AddChar.zmodChar_apply]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hζ, one_pow]
    norm_num
  have hinv : (stdAddChar p)⁻¹ a * stdAddChar p a = 1 := by
    rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hne : stdAddChar p a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

lemma dirichlet_star_eq_inv {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (a : ZMod p) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    let d := Fintype.card (ZMod p)ˣ
    have hd : 0 < d := Fintype.card_pos
    have hpow : (χ u) ^ d = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod p)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hd)).mp
        (by rw [← norm_pow, hpow, norm_one])
    have hmul : star (χ (u : ZMod p)) * χ (u : ZMod p) = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hinv : χ⁻¹ (u : ZMod p) * χ (u : ZMod p) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Units.isUnit u)]
    have hne : χ (u : ZMod p) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

lemma star_gaussSum_mul_self (p : ℕ) [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    star (gaussSum χ (stdAddChar p)) * gaussSum χ (stdAddChar p) = (p : ℂ) := by
  have hstar : star (gaussSum χ (stdAddChar p)) = gaussSum χ⁻¹ (stdAddChar p)⁻¹ := by
    simp only [gaussSum, star_sum, star_mul', dirichlet_star_eq_inv, stdAddChar_star_eq_inv,
      mul_comm]
  rw [hstar, mul_comm, gaussSum_mul_gaussSum_eq_card hχ (stdAddChar_isPrimitive p), ZMod.card]

/-- The `(p - 2) × (p - 2)` Pintz–Jacobi collar matrix `M^(p)` of Eq. (6.1) (exact `-N` sign). -/
noncomputable def collarMatrix (p N : ℕ) [Fact p.Prime] : Matrix (NonPrin p) (NonPrin p) ℂ :=
  Matrix.of fun χ₁ χ₂ =>
    (gaussSum χ₁.1 (stdAddChar p) * gaussSum χ₂.1 (stdAddChar p) *
      ∑ a : (ZMod p)ˣ, star (χ₁.1 (a : ZMod p)) * star (χ₂.1 (a : ZMod p)) *
        stdAddChar p (-((a : ZMod p) * (N : ZMod p)))) /
      (((p : ℂ) - 1) ^ 2)

/-- The anti-diagonal matrix `M_diag^(p)` supported on `χ₂ = χ₁⁻¹`. -/
noncomputable def collarDiag (p N : ℕ) [Fact p.Prime] : Matrix (NonPrin p) (NonPrin p) ℂ :=
  Matrix.of fun χ₁ χ₂ => if χ₂.1 = χ₁.1⁻¹ then collarMatrix p N χ₁ χ₂ else 0

/-- The off-diagonal Jacobi collar kernel `K_off^(p) = M^(p) - M_diag^(p)`. -/
noncomputable def collarKoff (p N : ℕ) [Fact p.Prime] : Matrix (NonPrin p) (NonPrin p) ℂ :=
  collarMatrix p N - collarDiag p N

/-- The `(p - 1) × (p - 2)` Gauss–Fourier isometry `U_{a, χ} = τ(χ) star(χ(a)) / √(p(p-1))`. -/
noncomputable def unitaryU (p : ℕ) [Fact p.Prime] : Matrix (ZMod p)ˣ (NonPrin p) ℂ :=
  Matrix.of fun a χ =>
    gaussSum χ.1 (stdAddChar p) * star (χ.1 (a : ZMod p)) /
      ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)

/-- The `(p - 1) × (p - 1)` square extension `Ũ = [e₀, U]` indexed by `Unit ⊕ NonPrin p`. -/
noncomputable def unitaryUTilde (p : ℕ) [Fact p.Prime] : Matrix (ZMod p)ˣ (Unit ⊕ NonPrin p) ℂ :=
  Matrix.of fun a col =>
    match col with
    | Sum.inl () => ((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹
    | Sum.inr χ => unitaryU p a χ

/-- Diagonal unitary phase matrix `D = diag(e(-aN/p))_{a ∈ (ZMod p)ˣ}`. -/
noncomputable def phaseDiag (p N : ℕ) [Fact p.Prime] : Matrix (ZMod p)ˣ (ZMod p)ˣ ℂ :=
  Matrix.diagonal fun a : (ZMod p)ˣ => stdAddChar p (-((a : ZMod p) * (N : ZMod p)))

/-- `Fintype.card (NonPrin p) = p - 2` for every prime `p`. -/
theorem card_nonPrin (p : ℕ) [Fact p.Prime] :
    Fintype.card (NonPrin p) = p - 2 := by
  have hp : p.Prime := Fact.out
  have htot : Fintype.card (DirichletCharacter ℂ p) = p - 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p,
      Nat.totient_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  have hcompl : Fintype.card (NonPrin p) = Fintype.card (DirichletCharacter ℂ p) - 1 := by
    classical
    have h1 : Fintype.card {χ : DirichletCharacter ℂ p // χ = 1} = 1 := Fintype.card_unique
    simpa only [NonPrin, ne_eq, h1] using
      Fintype.card_subtype_compl (fun χ : DirichletCharacter ℂ p => χ = 1)
  omega

/-- **Theorem D1 (Part 1a — Unitarity of `Ũ` and `U`).**
For every prime `p ≥ 3`, `Ũᴴ * Ũ = 1` (hence `Uᴴ * U = 1`). -/
theorem unitaryUTilde_conjTranspose_mul_self (p : ℕ) [Fact p.Prime] :
    (unitaryUTilde p)ᴴ * unitaryUTilde p = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hphi_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hcard_u : (Fintype.card (ZMod p)ˣ : ℂ) = (p : ℂ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.cast_sub (by omega)]
    simp
  have hsum_units : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      ∑ a : (ZMod p)ˣ, χ (a : ZMod p) = 0 := by
    intro χ hχ
    have h0 : ∑ x : ZMod p, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have hsplit : ∑ x : ZMod p, χ x = χ 0 + ∑ a : (ZMod p)ˣ, χ (a : ZMod p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1; symm
      refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _; exact Finset.mem_erase.mpr ⟨Units.ne_zero a, Finset.mem_univ _⟩
      · intro a₁ _ a₂ _ h; exact Units.ext h
      · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
    rw [h0, MulChar.map_nonunit χ not_isUnit_zero, zero_add] at hsplit
    exact hsplit.symm
  ext col₁ col₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rcases col₁ with ⟨⟩ | χ₁ <;> rcases col₂ with ⟨⟩ | χ₂
  · simp only [unitaryUTilde, Matrix.of_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard_u]
    have hstar : star (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) := by simp
    rw [hstar]
    have hsq : (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)) ^ 2 = (p : ℂ) - 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hphi_pos.le]
      push_cast; rfl
    have hne : (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hphi_pos)
    rw [← hsq, ← sq, ← mul_pow, mul_inv_cancel₀ hne, one_pow]
  · simp only [unitaryUTilde, unitaryU, Matrix.of_apply, reduceCtorEq, ↓reduceIte]
    have hpull : (∑ a : (ZMod p)ˣ,
        star (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) *
          (gaussSum χ₂.1 (stdAddChar p) * star (χ₂.1 (a : ZMod p)) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ))) =
        (star (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) * gaussSum χ₂.1 (stdAddChar p) /
          ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) *
          ∑ a : (ZMod p)ˣ, χ₂.1⁻¹ (a : ZMod p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dirichlet_star_eq_inv]
      ring
    rw [hpull, hsum_units χ₂.1⁻¹ (inv_ne_one.mpr χ₂.2), mul_zero]
  · simp only [unitaryUTilde, unitaryU, Matrix.of_apply, reduceCtorEq, ↓reduceIte]
    have hpull : (∑ a : (ZMod p)ˣ,
        star (gaussSum χ₁.1 (stdAddChar p) * star (χ₁.1 (a : ZMod p)) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) *
          (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹)) =
        (star (gaussSum χ₁.1 (stdAddChar p)) /
          ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ) *
          (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹)) *
          ∑ a : (ZMod p)ˣ, χ₁.1 (a : ZMod p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [star_div₀, star_mul', star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hpull, hsum_units χ₁.1 χ₁.2, mul_zero]
  · simp only [unitaryUTilde, unitaryU, Matrix.of_apply, Sum.inr.injEq]
    have hpull : (∑ a : (ZMod p)ˣ,
        star (gaussSum χ₁.1 (stdAddChar p) * star (χ₁.1 (a : ZMod p)) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) *
          (gaussSum χ₂.1 (stdAddChar p) * star (χ₂.1 (a : ZMod p)) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ))) =
        (star (gaussSum χ₁.1 (stdAddChar p)) * gaussSum χ₂.1 (stdAddChar p) /
          ((p : ℂ) * ((p : ℂ) - 1))) *
          ∑ a : (ZMod p)ˣ, (χ₁.1 * χ₂.1⁻¹) (a : ZMod p) := by
      have hsq : (((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) *
          (((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) = (p : ℂ) * ((p : ℂ) - 1) := by
        rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        push_cast; rfl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [star_div₀, star_mul', star_star, MulChar.mul_apply, ← dirichlet_star_eq_inv]
      simp only [Complex.star_def, Complex.conj_ofReal]
      calc
        conj (gaussSum χ₁.1 (stdAddChar p)) * χ₁.1 (a : ZMod p) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ) *
          (gaussSum χ₂.1 (stdAddChar p) * conj (χ₂.1 (a : ZMod p)) /
            ((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ))
          = (conj (gaussSum χ₁.1 (stdAddChar p)) * gaussSum χ₂.1 (stdAddChar p)) *
              (χ₁.1 (a : ZMod p) * conj (χ₂.1 (a : ZMod p))) /
              ((((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) *
                (((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ))) := by ring
        _ = (conj (gaussSum χ₁.1 (stdAddChar p)) * gaussSum χ₂.1 (stdAddChar p) /
              ((p : ℂ) * ((p : ℂ) - 1))) *
              (χ₁.1 (a : ZMod p) * conj (χ₂.1 (a : ZMod p))) := by rw [hsq]; ring
    rw [hpull]
    by_cases hEq : χ₁ = χ₂
    · subst hEq
      simp only [↓reduceIte, mul_inv_cancel]
      have hsum1 : ∑ a : (ZMod p)ˣ, (1 : DirichletCharacter ℂ p) (a : ZMod p) = (p : ℂ) - 1 := by
        simp only [MulChar.one_apply (Units.isUnit _), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, hcard_u]
      rw [hsum1, star_gaussSum_mul_self p χ₁.2]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hphiC : (p : ℂ) - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      field_simp [hpC, hphiC]
    · simp only [hEq, ↓reduceIte]
      have hne1 : χ₁.1 * χ₂.1⁻¹ ≠ 1 := by
        intro h1
        apply hEq
        apply Subtype.ext
        exact mul_inv_eq_one.mp h1
      rw [hsum_units (χ₁.1 * χ₂.1⁻¹) hne1, mul_zero]

/-- **Theorem D1 (Part 1b — Exact Unitary Factorization `M^(p) = (p/(p-1)) • (Uᵀ D U)`, Eq. (6.2)).** -/
theorem collarMatrix_eq_U_transpose_D_U (p N : ℕ) [Fact p.Prime] :
    collarMatrix p N =
      (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • ((unitaryU p)ᵀ * phaseDiag p N * unitaryU p) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hphi_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hphiC : (p : ℂ) - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hsq : (((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) ^ 2 = (p : ℂ) * ((p : ℂ) - 1) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; rfl
  ext χ₁ χ₂
  simp only [collarMatrix, unitaryU, phaseDiag, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hne : (((Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  push_cast
  field_simp [hpC, hphiC, hne]
  rw [hsq]
  ring

/-- **Theorem D1 (Complete Concrete Prime-Collar Theorem).**
For EVERY prime `p ≥ 5` and EVERY `N` with `p ∤ N` (`(N : ZMod p) ≠ 0`),
letting `M₀ := Uᵀ D U` and `c_χ := (Ũᵀ D Ũ)_{inr χ, inl ()}`:
1. `M^(p) = (p/(p-1)) • M₀` with `Uᴴ U = 1`;
2. `M₀ᴴ M₀ = I - (star c) cᵀ` with `‖c‖₂² = 1 - 1/(p-1)²` and `dim (star c)ᗮ = p - 3`;
3. `M^(p)` has exact singular values `p/(p-1)` on `(star c)ᗮ` (dim `p - 3`) and
   `p/(p-1)²` on `star c ≠ 0` (dim `1`);
4. `K_off^(p) = M^(p) - M_diag^(p)` satisfies the exact codimension-1 near-isometry bounds
   `(p/(p-1) - p/(p-1)²) ‖x‖₂ ≤ ‖K_off^(p) x‖₂ ≤ (p/(p-1) + p/(p-1)²) ‖x‖₂` for all `x ∈ (star c)ᗮ`,
   and `‖K_off^(p) (star c)‖₂ ≤ (2p/(p-1)²) ‖star c‖₂`. -/
theorem collar_theorem_D1 (p N : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hN : (N : ZMod p) ≠ 0) :
    let M₀ : Matrix (NonPrin p) (NonPrin p) ℂ := (unitaryU p)ᵀ * phaseDiag p N * unitaryU p
    let W : Matrix (Unit ⊕ NonPrin p) (Unit ⊕ NonPrin p) ℂ :=
      (unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p
    let c : NonPrin p → ℂ := fun χ => W (Sum.inr χ) (Sum.inl ())
    collarMatrix p N = (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) • M₀ ∧
    M₀ᴴ * M₀ = 1 - rankOneProj c ∧
    l2Sq c = 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧
    Module.finrank ℂ (orthSubspace c) = p - 3 ∧
    (∀ x ∈ orthSubspace c,
      l2Norm ((collarMatrix p N).mulVec x) = ((p : ℝ) / ((p : ℝ) - 1)) * l2Norm x) ∧
    (l2Norm ((collarMatrix p N).mulVec (star c)) =
      ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c)) ∧
    (∀ x ∈ orthSubspace c,
      ((p : ℝ) / ((p : ℝ) - 1) - (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x ≤
        l2Norm ((collarKoff p N).mulVec x) ∧
      l2Norm ((collarKoff p N).mulVec x) ≤
        ((p : ℝ) / ((p : ℝ) - 1) + (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x) ∧
    (l2Norm ((collarKoff p N).mulVec (star c)) ≤
      (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm (star c)) := by
  intro M₀ W c
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hphi_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hU_unit : (unitaryUTilde p)ᴴ * unitaryUTilde p = 1 :=
    unitaryUTilde_conjTranspose_mul_self p
  -- Equiv between `(ZMod p)ˣ` and `Unit ⊕ NonPrin p` (both have card `p - 1`)
  have hcard_eq : Fintype.card (ZMod p)ˣ = Fintype.card (Unit ⊕ NonPrin p) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, Fintype.card_sum,
      Fintype.card_unique, card_nonPrin p]
    omega
  let eIdx : (ZMod p)ˣ ≃ (Unit ⊕ NonPrin p) := Fintype.equivOfCardEq hcard_eq
  have hU_right : unitaryUTilde p * (unitaryUTilde p)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv eIdx.symm).mp hU_unit
  have hU_trans : (unitaryUTilde p)ᵀᴴ * (unitaryUTilde p)ᵀ = 1 := by
    -- `(Aᵀ)ᴴ * Aᵀ = (A * Aᴴ)ᵀ = 1ᵀ = 1`
    have h1 : (unitaryUTilde p)ᵀᴴ * (unitaryUTilde p)ᵀ =
        (unitaryUTilde p * (unitaryUTilde p)ᴴ)ᵀ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, mul_comm]
    rw [h1, hU_right, Matrix.transpose_one]
  -- `D` is diagonal unitary: `Dᴴ * D = 1`
  have hD_unit : (phaseDiag p N)ᴴ * phaseDiag p N = 1 := by
    ext a b
    simp only [phaseDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [Pi.star_apply, stdAddChar_star_eq_inv, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
        neg_add_cancel, AddChar.map_zero_eq_one]
    · rfl
  -- Therefore `W = Ũᵀ D Ũ` is unitary: `Wᴴ * W = 1`
  have hW_unit : Wᴴ * W = 1 := by
    change ((unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p)ᴴ *
        ((unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      (unitaryUTilde p)ᴴ * ((phaseDiag p N)ᴴ * (unitaryUTilde p)ᵀᴴ) *
          ((unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p)
        = (unitaryUTilde p)ᴴ * ((phaseDiag p N)ᴴ *
            (((unitaryUTilde p)ᵀᴴ * (unitaryUTilde p)ᵀ) * phaseDiag p N)) *
            unitaryUTilde p := by simp only [Matrix.mul_assoc]
      _ = (unitaryUTilde p)ᴴ * ((phaseDiag p N)ᴴ * phaseDiag p N) * unitaryUTilde p := by
            rw [hU_trans, Matrix.one_mul]
      _ = (unitaryUTilde p)ᴴ * unitaryUTilde p := by
            rw [hD_unit, Matrix.mul_one]
      _ = 1 := hU_unit
  -- Express `W` as `fromBlocks w₀₀ cMatᵀ cMat M₀`
  let w₀₀ : Matrix Unit Unit ℂ := Matrix.of fun _ _ => W (Sum.inl ()) (Sum.inl ())
  let cMat : Matrix (NonPrin p) Unit ℂ := Matrix.of fun χ _ => W (Sum.inr χ) (Sum.inl ())
  have hW_sym : Wᵀ = W := by
    change ((unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p)ᵀ =
      (unitaryUTilde p)ᵀ * phaseDiag p N * unitaryUTilde p
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      phaseDiag, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hW_blk : W = Matrix.fromBlocks w₀₀ cMatᵀ cMat M₀ := by
    ext (⟨⟩ | χ₁) (⟨⟩ | χ₂)
    · rfl
    · have := congrFun (congrFun hW_sym (Sum.inl ())) (Sum.inr χ₂)
      simpa [cMat, Matrix.fromBlocks, Matrix.transpose_apply] using this.symm
    · rfl
    · simp only [W, M₀, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply,
        unitaryUTilde, Matrix.of_apply]
  rw [hW_blk] at hW_unit
  have hblks := unitary_sym_block_identities w₀₀ cMat M₀ hW_unit
  -- Evaluate `w₀₀ () () = -1 / (p - 1)` using `p ∤ N`
  have hw00 : w₀₀ () () = -((p : ℂ) - 1)⁻¹ := by
    simp only [w₀₀, W, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      phaseDiag, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, unitaryUTilde]
    have hsum_all : ∑ x : ZMod p, stdAddChar p (-(x * (N : ZMod p))) = 0 := by
      have hprim := stdAddChar_isPrimitive p
      have hne1 : (stdAddChar p).mulShift (-(N : ZMod p)) ≠ 1 := by
        intro h1
        have hnegN : -(N : ZMod p) ≠ 0 := neg_ne_zero.mpr hN
        exact hprim hnegN h1
      have h0 := AddChar.sum_eq_zero_of_ne_one hne1
      simpa [AddChar.mulShift_apply, mul_comm, mul_neg] using h0
    have hsum_u : ∑ a : (ZMod p)ˣ, stdAddChar p (-((a : ZMod p) * (N : ZMod p))) = -1 := by
      have hsplit : (∑ x : ZMod p, stdAddChar p (-(x * (N : ZMod p)))) =
          stdAddChar p (-(0 * (N : ZMod p))) +
            ∑ a : (ZMod p)ˣ, stdAddChar p (-((a : ZMod p) * (N : ZMod p))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        congr 1
        symm
        refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ ?_
        · intro a _
          exact Finset.mem_erase.mpr ⟨Units.ne_zero a, Finset.mem_univ _⟩
        · intro a₁ _ a₂ _ h; exact Units.ext h
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_all, zero_mul, neg_zero, AddChar.map_zero_eq_one] at hsplit
      linear_combination -hsplit
    have hpull : (∑ x : (ZMod p)ˣ,
        (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) *
          stdAddChar p (-((x : ZMod p) * (N : ZMod p))) *
          (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹)) =
        (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)⁻¹) ^ 2 *
          ∑ x : (ZMod p)ˣ, stdAddChar p (-((x : ZMod p) * (N : ZMod p))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, hsum_u]
    have hsq : (((Real.sqrt ((p : ℝ) - 1) : ℝ) : ℂ)) ^ 2 = (p : ℂ) - 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hphi_pos.le]; push_cast; rfl
    rw [inv_pow, hsq]
    ring
  have hc_norm : l2Sq c = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have h1 := hblks.1
    have hwn : ‖w₀₀ () ()‖ ^ 2 = 1 / ((p : ℝ) - 1) ^ 2 := by
      rw [hw00, norm_neg, norm_inv]
      have hre : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
        rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hphi_pos.le]
      rw [hre, inv_pow, one_div]
    change ‖w₀₀ () ()‖ ^ 2 + l2Sq c = 1 at h1
    linarith
  -- Operator norm bound on anti-diagonal `collarDiag p N`: `‖M_diag x‖₂ = (p/(p-1)²) ‖x‖₂`
  have hdiag_bound : ∀ x : NonPrin p → ℂ,
      l2Norm ((collarDiag p N).mulVec x) ≤ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * l2Norm x := by
    intro x
    have hsq_eq : l2Sq ((collarDiag p N).mulVec x) =
        ((p : ℝ) / ((p : ℝ) - 1) ^ 2) ^ 2 * l2Sq x := by
      -- For each `χ₁`, only `χ₂ = χ₁⁻¹` contributes, with entry norm `p / (p - 1)²`
      have hcol_norm : ∀ χ₁ : NonPrin p,
          ‖collarMatrix p N χ₁ ⟨χ₁.1⁻¹, inv_ne_one.mpr χ₁.2⟩‖ = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
        intro χ₁
        simp only [collarMatrix, Matrix.of_apply]
        have hsum_a : ∑ a : (ZMod p)ˣ,
            star (χ₁.1 (a : ZMod p)) * star (χ₁.1⁻¹ (a : ZMod p)) *
              stdAddChar p (-((a : ZMod p) * (N : ZMod p))) = -1 := by
          have h1 : ∀ a : (ZMod p)ˣ,
              star (χ₁.1 (a : ZMod p)) * star (χ₁.1⁻¹ (a : ZMod p)) = 1 := fun a => by
            rw [dirichlet_star_eq_inv, dirichlet_star_eq_inv, inv_inv, ← MulChar.mul_apply,
              inv_mul_cancel, MulChar.one_apply (Units.isUnit a)]
          simp_rw [h1, one_mul]
          -- Reuse the exact same sum of `e(-aN/p)` over units = `-1`
          have hsum_all : ∑ y : ZMod p, stdAddChar p (-(y * (N : ZMod p))) = 0 := by
            have hprim := stdAddChar_isPrimitive p
            have hne1 : (stdAddChar p).mulShift (-(N : ZMod p)) ≠ 1 := fun h1 =>
              hprim (neg_ne_zero.mpr hN) h1
            simpa [AddChar.mulShift_apply, mul_comm, mul_neg] using
              AddChar.sum_eq_zero_of_ne_one hne1
          have hsplit : (∑ y : ZMod p, stdAddChar p (-(y * (N : ZMod p)))) =
              stdAddChar p (-(0 * (N : ZMod p))) +
                ∑ a : (ZMod p)ˣ, stdAddChar p (-((a : ZMod p) * (N : ZMod p))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
            congr 1; symm
            refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ ?_
            · intro a _; exact Finset.mem_erase.mpr ⟨Units.ne_zero a, Finset.mem_univ _⟩
            · intro a₁ _ a₂ _ h; exact Units.ext h
            · intro y hy; exact ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsum_all, zero_mul, neg_zero, AddChar.map_zero_eq_one] at hsplit
          linear_combination -hsplit
        rw [hsum_a, norm_div, norm_mul, norm_mul, norm_neg, norm_one, mul_one, norm_pow]
        have hgn : ∀ ψ : DirichletCharacter ℂ p, ψ ≠ 1 →
            ‖gaussSum ψ (stdAddChar p)‖ = Real.sqrt (p : ℝ) := fun ψ hψ => by
          have hs := star_gaussSum_mul_self p hψ
          have hre := congrArg Complex.re hs
          have hsq' : (star (gaussSum ψ (stdAddChar p)) * gaussSum ψ (stdAddChar p)).re =
              ‖gaussSum ψ (stdAddChar p)‖ ^ 2 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            exact_mod_cast Complex.ofReal_re _
          rw [hsq', Complex.natCast_re] at hre
          rw [← Real.sqrt_sq (norm_nonneg _), hre]
        rw [hgn χ₁.1 χ₁.2, hgn χ₁.1⁻¹ (inv_ne_one.mpr χ₁.2),
          Real.mul_self_sqrt (by positivity)]
        have hre : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
          rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hphi_pos.le]
        rw [hre]
      unfold l2Sq
      have hterm : ∀ χ₁ : NonPrin p,
          ‖((collarDiag p N).mulVec x) χ₁‖ ^ 2 =
            ((p : ℝ) / ((p : ℝ) - 1) ^ 2) ^ 2 * ‖x ⟨χ₁.1⁻¹, inv_ne_one.mpr χ₁.2⟩‖ ^ 2 := by
        intro χ₁
        simp only [Matrix.mulVec, dotProduct, collarDiag, Matrix.of_apply]
        rw [Finset.sum_eq_single (⟨χ₁.1⁻¹, inv_ne_one.mpr χ₁.2⟩ : NonPrin p)]
        · simp only [↓reduceIte, norm_mul, hcol_norm χ₁, mul_pow]
        · intro χ₂ _ hne
          have hne' : χ₂.1 ≠ χ₁.1⁻¹ := fun h => hne (Subtype.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      -- Reindex `χ₁ ↦ χ₁⁻¹` (involution on `NonPrin p`)
      refine Finset.sum_bij (fun χ₁ _ => (⟨χ₁.1⁻¹, inv_ne_one.mpr χ₁.2⟩ : NonPrin p))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h
        exact Subtype.ext (inv_injective (congrArg Subtype.val h))
      · intro b _
        refine ⟨⟨b.1⁻¹, inv_ne_one.mpr b.2⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext (inv_inv b.1)
    rw [l2Norm, l2Norm, hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hfac := collarMatrix_eq_U_transpose_D_U p N
  have habs := collar_exact_sv_and_near_isometry hp3 M₀ (collarDiag p N) c hblks.2 hc_norm hdiag_bound
  have hdim : Module.finrank ℂ (orthSubspace c) = p - 3 := by
    rw [orthSubspace_finrank c habs.1, card_nonPrin p]
    omega
  refine ⟨hfac, hblks.2, hc_norm, hdim, ?_, ?_, ?_, ?_⟩
  · rw [hfac]; exact habs.2.1
  · rw [hfac]; exact habs.2.2.1
  · unfold collarKoff; rw [hfac]; exact habs.2.2.2.1
  · unfold collarKoff; rw [hfac]; exact habs.2.2.2.2

end GoldbachObstructionsII.TakagiCollar
