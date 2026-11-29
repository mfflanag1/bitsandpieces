import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Theorem B (Tier-0 Algebraic Core): Signed Ihara–Bass Trace Collapse and Rank-1 Saturation

This module formalizes the elementary algebraic and combinatorial core of Theorem B:
1. Even-degree gauge invariance for arbitrary `±1` diagonal twists on matrix Gram traces
   `Tr(((D₁ M D₂)(D₁ M D₂)ᵀ)^r) = Tr((M Mᵀ)^r)` and general even-degree bipartite multigraph
   contractions.
2. The signed Hashimoto non-backtracking matrix `B` on a finite simple bipartite graph `G₀`
   (both general `{0, ±1}` bipartite graphs and complete bipartite `K_{m,n}`), including:
   - the exact cleared-denominator Signed Ihara–Bass polynomial identity in `ℤ[X]`,
   - exact closed-form `Tr(B^2) = 0` and `Tr(B^4)` formulas, and their exact match to the
     Chebyshev trace-polynomial expansion in `(m, n, T₁, T₂)`.
3. Exact rank-1 saturation of the `2`-multiplicative tower adversary `g_tower` on dyadic boxes
   `4 U₀ V₀ ≤ 2^(k-1)` and 3-tensors `8 A B V ≤ 2^(k-1)`, exact odd-box saturation of `f₈`,
   and concrete sharpness counterexamples showing both thresholds are sharp.
-/

open scoped Matrix BigOperators
open Polynomial

namespace GoldbachObstructionsII.SignedIharaBass

/-! ## Section 1: Even-Degree Gauge Invariance -/

/-- Rank-1 diagonal gauge twist `D₁ M D₂` of a bipartite matrix `M`. -/
def gaugeTwist {U V R : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [CommRing R] (M : Matrix U V R) (ε : U → R) (η : V → R) : Matrix U V R :=
  Matrix.diagonal ε * M * Matrix.diagonal η

lemma diagonal_mul_self_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {d : α → R} (hd : ∀ i, d i ^ 2 = 1) :
    Matrix.diagonal d * Matrix.diagonal d = (1 : Matrix α α R) := by
  ext i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · simpa [sq] using hd i
  · rfl

lemma gaugeTwist_mul_transpose {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) {ε : U → R} {η : V → R} (hη : ∀ v, η v ^ 2 = 1) :
    gaugeTwist M ε η * (gaugeTwist M ε η)ᵀ =
      Matrix.diagonal ε * (M * Mᵀ) * Matrix.diagonal ε := by
  unfold gaugeTwist
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose]
  calc
    Matrix.diagonal ε * M * Matrix.diagonal η *
        (Matrix.diagonal η * (Mᵀ * Matrix.diagonal ε))
      = Matrix.diagonal ε * M * (Matrix.diagonal η * Matrix.diagonal η) *
          (Mᵀ * Matrix.diagonal ε) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ε * M * (1 : Matrix V V R) * (Mᵀ * Matrix.diagonal ε) := by
          rw [diagonal_mul_self_eq_one hη]
    _ = Matrix.diagonal ε * (M * Mᵀ) * Matrix.diagonal ε := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma gaugeTwist_gram_pow {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) {ε : U → R} {η : V → R}
    (hε : ∀ u, ε u ^ 2 = 1) (hη : ∀ v, η v ^ 2 = 1) (r : ℕ) :
    (gaugeTwist M ε η * (gaugeTwist M ε η)ᵀ) ^ r =
      Matrix.diagonal ε * ((M * Mᵀ) ^ r) * Matrix.diagonal ε := by
  induction r with
  | zero =>
    simp [diagonal_mul_self_eq_one hε]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, gaugeTwist_mul_transpose M hη]
    calc
      Matrix.diagonal ε * (M * Mᵀ) ^ k * Matrix.diagonal ε *
          (Matrix.diagonal ε * (M * Mᵀ) * Matrix.diagonal ε)
        = Matrix.diagonal ε * (M * Mᵀ) ^ k *
            (Matrix.diagonal ε * Matrix.diagonal ε) * (M * Mᵀ) * Matrix.diagonal ε := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ε * (M * Mᵀ) ^ k * (1 : Matrix U U R) * (M * Mᵀ) * Matrix.diagonal ε := by
            rw [diagonal_mul_self_eq_one hε]
      _ = Matrix.diagonal ε * ((M * Mᵀ) ^ k * (M * Mᵀ)) * Matrix.diagonal ε := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Theorem B (Part 4a — Matrix Gram Trace Gauge Invariance).**
For any `±1` diagonal signs `ε, η` and any `r : ℕ`,
`Tr(((D₁ M D₂)(D₁ M D₂)ᵀ)^r) = Tr((M Mᵀ)^r)`. -/
theorem gaugeTwist_trace_gram_pow {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) {ε : U → R} {η : V → R}
    (hε : ∀ u, ε u ^ 2 = 1) (hη : ∀ v, η v ^ 2 = 1) (r : ℕ) :
    Matrix.trace ((gaugeTwist M ε η * (gaugeTwist M ε η)ᵀ) ^ r) =
      Matrix.trace ((M * Mᵀ) ^ r) := by
  rw [gaugeTwist_gram_pow M hε hη r, Matrix.trace_mul_cycle,
    diagonal_mul_self_eq_one hε, Matrix.one_mul]

/-- Helper: product of signs along a multigraph edge list equals `1` if every vertex has even
multiplicity. -/
lemma list_prod_sign_eq_one {A U R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (f : A → U) (ε : U → R) (hε : ∀ u, ε u ^ 2 = 1)
    (l : List A) (heven : ∀ a : A, Even (l.count a)) :
    (l.map (fun a => ε (f a))).prod = 1 := by
  have hprod : ∀ xs : List A, (xs.map (fun a => ε (f a))).prod = ∏ a : A, ε (f a) ^ (xs.count a) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons, beq_iff_eq]
      have hsplit : (∏ a : A, ε (f a) ^ (xs.count a + if x = a then 1 else 0)) =
          (∏ a : A, ε (f a) ^ (xs.count a)) * (∏ a : A, ε (f a) ^ (if x = a then 1 else 0)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => pow_add _ _ _
      rw [hsplit]
      have hsingle : (∏ a : A, ε (f a) ^ (if x = a then 1 else 0)) = ε (f x) := by
        rw [Finset.prod_eq_single x]
        · simp
        · intro b _ hbx
          simp [Ne.symm hbx]
        · intro hx
          exact absurd (Finset.mem_univ x) hx
      rw [hsingle, mul_comm]
  rw [hprod l]
  refine Finset.prod_eq_one fun a _ => ?_
  rcases heven a with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, hε (f a), one_pow]

/-- **Theorem B (Part 4a — General Even-Degree Multigraph Contraction Gauge Invariance).**
For any finite bipartite multigraph edge list `edges` in which every left and right vertex has
even degree, the contraction `∑ u, ∑ v, ∏_{(i,j) ∈ edges} M(u i, v j)` is invariant under
arbitrary `±1` rank-1 gauge twists. -/
theorem even_degree_contraction_gauge_invariant
    {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) {ε : U → R} {η : V → R}
    (hε : ∀ u, ε u ^ 2 = 1) (hη : ∀ v, η v ^ 2 = 1)
    (edges : List (A × B))
    (hA : ∀ a : A, Even ((edges.map Prod.fst).count a))
    (hB : ∀ b : B, Even ((edges.map Prod.snd).count b)) :
    (∑ u : A → U, ∑ v : B → V,
        (edges.map (fun e => gaugeTwist M ε η (u e.1) (v e.2))).prod) =
      ∑ u : A → U, ∑ v : B → V, (edges.map (fun e => M (u e.1) (v e.2))).prod := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hentry : ∀ e : A × B,
      gaugeTwist M ε η (u e.1) (v e.2) = ε (u e.1) * M (u e.1) (v e.2) * η (v e.2) := by
    intro e
    simp [gaugeTwist, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hlist : ∀ es : List (A × B),
      (es.map (fun e => gaugeTwist M ε η (u e.1) (v e.2))).prod =
        ((es.map Prod.fst).map (fun a => ε (u a))).prod *
          (es.map (fun e => M (u e.1) (v e.2))).prod *
          ((es.map Prod.snd).map (fun b => η (v b))).prod := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.prod_cons, hentry, ih]
      simp only [List.map_cons, List.prod_cons]
      ring
  rw [hlist edges, list_prod_sign_eq_one u ε hε _ hA, list_prod_sign_eq_one v η hη _ hB]
  ring

/-! ## Section 2: Signed Hashimoto Matrix and Exact Ihara–Bass Identity -/

/-- Bipartite signed adjacency matrix `A = [[0, M], [Mᵀ, 0]]` on `U ⊕ V`. -/
def bipartiteAdj {U V R : Type*} [Zero R] (M : Matrix U V R) : Matrix (U ⊕ V) (U ⊕ V) R :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- Directed edges of a finite simple bipartite graph with edge set `E : Finset (U × V)`:
`inl e` is `e.1 → e.2`, `inr e` is `e.2 → e.1`. -/
abbrev DirEdge {U V : Type*} (E : Finset (U × V)) := E ⊕ E

/-- Signed Hashimoto non-backtracking matrix `B` on a finite simple bipartite graph `G₀ = (U ⊔ V, E)`
with signed edge weights `M : Matrix U V R`. -/
def hashimotoMatrix {U V R : Type*} [DecidableEq U] [DecidableEq V] [Zero R]
    (M : Matrix U V R) (E : Finset (U × V)) : Matrix (DirEdge E) (DirEdge E) R :=
  Matrix.fromBlocks
    0
    (Matrix.of fun e₁ e₂ =>
      if e₁.1.2 = e₂.1.2 ∧ e₁.1.1 ≠ e₂.1.1 then M e₁.1.1 e₁.1.2 else 0)
    (Matrix.of fun e₁ e₂ =>
      if e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 then M e₁.1.1 e₁.1.2 else 0)
    0

/-- Incidence matrix `L : (U ⊕ V) × DirEdge E` selecting the source vertex of a directed edge. -/
def incL {U V R : Type*} [DecidableEq U] [DecidableEq V] [Zero R] [One R]
    (E : Finset (U × V)) : Matrix (U ⊕ V) (DirEdge E) R :=
  Matrix.fromBlocks
    (Matrix.of fun u e => if u = e.1.1 then 1 else 0) 0
    0 (Matrix.of fun v e => if v = e.1.2 then 1 else 0)

/-- Weighted terminal incidence matrix `R : DirEdge E × (U ⊕ V)`. -/
def incR {U V R : Type*} [DecidableEq U] [DecidableEq V] [Zero R]
    (M : Matrix U V R) (E : Finset (U × V)) : Matrix (DirEdge E) (U ⊕ V) R :=
  Matrix.fromBlocks
    0 (Matrix.of fun e v => if e.1.2 = v then M e.1.1 e.1.2 else 0)
    (Matrix.of fun e u => if e.1.1 = u then M e.1.1 e.1.2 else 0) 0

/-- Signed edge-reversal involution `J_wt` on `DirEdge E`. -/
def reversalJ {U V R : Type*} [DecidableEq U] [DecidableEq V] [Zero R]
    (M : Matrix U V R) (E : Finset (U × V)) : Matrix (DirEdge E) (DirEdge E) R :=
  Matrix.fromBlocks
    0 (Matrix.diagonal fun e : E => M e.1.1 e.1.2)
    (Matrix.diagonal fun e : E => M e.1.1 e.1.2) 0

/-- Vertex degree in `U` with respect to `E`. -/
def degU {U V : Type*} [DecidableEq U] (E : Finset (U × V)) (u : U) : ℕ :=
  (E.filter fun e => e.1 = u).card

/-- Vertex degree in `V` with respect to `E`. -/
def degV {U V : Type*} [DecidableEq V] (E : Finset (U × V)) (v : V) : ℕ :=
  (E.filter fun e => e.2 = v).card

/-- Diagonal vertex degree matrix `D₀` on `U ⊕ V`. -/
def degMat {U V R : Type*} [DecidableEq U] [DecidableEq V] [CommRing R]
    (E : Finset (U × V)) : Matrix (U ⊕ V) (U ⊕ V) R :=
  Matrix.fromBlocks
    (Matrix.diagonal fun u => (degU E u : R)) 0
    0 (Matrix.diagonal fun v => (degV E v : R))

lemma fromBlocks_sub {m n o p R : Type*} [Sub R]
    (A₁ A₂ : Matrix m n R) (B₁ B₂ : Matrix m p R)
    (C₁ C₂ : Matrix o n R) (D₁ D₂ : Matrix o p R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> simp

lemma trace_fromBlocks {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag]

lemma incR_mul_incL_sub_reversalJ {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V)) :
    incR M E * incL E - reversalJ M E = hashimotoMatrix M E := by
  unfold incR incL reversalJ hashimotoMatrix
  rw [Matrix.fromBlocks_multiply, fromBlocks_sub]
  congr 1
  · ext e₁ e₂; simp
  · ext e₁ e₂
    simp only [Matrix.zero_mul, zero_add,
      Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.sub_apply]
    rw [Finset.sum_eq_single e₁.1.2]
    · by_cases hv : e₁.1.2 = e₂.1.2
      · by_cases hu : e₁.1.1 = e₂.1.1
        · have heq : e₁ = e₂ := Subtype.ext (Prod.ext hu hv)
          simp [heq]
        · have hne : e₁ ≠ e₂ := fun h => hu (congrArg (fun x => x.1.1) h)
          simp [hv, hu, hne]
      · have hne : e₁ ≠ e₂ := fun h => hv (congrArg (fun x => x.1.2) h)
        simp [hv, hne]
    · intro v _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext e₁ e₂
    simp only [Matrix.zero_mul, add_zero,
      Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.sub_apply]
    rw [Finset.sum_eq_single e₁.1.1]
    · by_cases hu : e₁.1.1 = e₂.1.1
      · by_cases hv : e₁.1.2 = e₂.1.2
        · have heq : e₁ = e₂ := Subtype.ext (Prod.ext hu hv)
          simp [heq]
        · have hne : e₁ ≠ e₂ := fun h => hv (congrArg (fun x => x.1.2) h)
          simp [hu, hv, hne]
      · have hne : e₁ ≠ e₂ := fun h => hu (congrArg (fun x => x.1.1) h)
        simp [hu, hne]
    · intro u _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext e₁ e₂; simp

lemma incL_mul_incR {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V))
    (hSupp : ∀ u v, (u, v) ∉ E → M u v = 0) :
    incL E * incR M E = bipartiteAdj M := by
  unfold incL incR bipartiteAdj
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · ext u₁ u₂; simp
  · ext u v
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero,
      Matrix.mul_apply, Matrix.of_apply]
    by_cases hmem : (u, v) ∈ E
    · rw [Finset.sum_eq_single (⟨(u, v), hmem⟩ : E)]
      · simp
      · intro e _ hne
        by_cases h1 : u = e.1.1
        · by_cases h2 : e.1.2 = v
          · exact absurd (Subtype.ext (Prod.ext h1.symm h2)) hne
          · simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hSupp u v hmem]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : u = e.1.1
      · by_cases h2 : e.1.2 = v
        · exfalso; apply hmem
          have he : (u, v) = e.1 := Prod.ext h1 h2.symm
          exact he ▸ e.2
        · simp [h1, h2]
      · simp [h1]
  · ext v u
    simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, zero_add,
      Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    by_cases hmem : (u, v) ∈ E
    · rw [Finset.sum_eq_single (⟨(u, v), hmem⟩ : E)]
      · simp
      · intro e _ hne
        by_cases h1 : v = e.1.2
        · by_cases h2 : e.1.1 = u
          · exact absurd (Subtype.ext (Prod.ext h2 h1.symm)) hne
          · simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hSupp u v hmem]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : v = e.1.2
      · by_cases h2 : e.1.1 = u
        · exfalso; apply hmem
          have he : (u, v) = e.1 := Prod.ext h2.symm h1
          exact he ▸ e.2
        · simp [h1, h2]
      · simp [h1]
  · ext v₁ v₂; simp

lemma reversalJ_sq {U V R : Type*} [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V))
    (hM : ∀ e ∈ E, M e.1 e.2 ^ 2 = 1) :
    reversalJ M E * reversalJ M E = 1 := by
  unfold reversalJ
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hd : (Matrix.diagonal fun e : E => M e.1.1 e.1.2) *
      (Matrix.diagonal fun e : E => M e.1.1 e.1.2) = 1 :=
    diagonal_mul_self_eq_one fun e => hM e.1 e.2
  simp [hd]

lemma incL_mul_reversalJ_mul_incR {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V))
    (hM : ∀ e ∈ E, M e.1 e.2 ^ 2 = 1) :
    incL E * reversalJ M E * incR M E = degMat E := by
  unfold incL reversalJ incR degMat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · ext u₁ u₂
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
      add_zero, zero_add, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      have hsum : (∑ x : E, if x.1.1 = u₁ then
            (if u₁ = x.1.1 then (1 : R) else 0) * M x.1.1 x.1.2 * M x.1.1 x.1.2 else 0) =
          ∑ e : E, if e.1.1 = u₁ then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e.1.1 = u₁
        · have hsq : M e.1.1 e.1.2 * M e.1.1 e.1.2 = 1 := by simpa [sq] using hM e.1 e.2
          rw [if_pos h, if_pos h, if_pos h.symm, one_mul, hsq]
        · rw [if_neg h, if_neg h]
      rw [hsum, Finset.sum_boole]
      congr 1
      rw [degU]
      refine Finset.card_bij (fun (e : E) _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.mpr ⟨e.2, he⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, heu⟩
        exact ⟨⟨e, heE⟩, by simp [heu], rfl⟩
    · simp only [hu, ite_false]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : u₁ = e.1.1
      · have h2 : e.1.1 ≠ u₂ := fun h => hu (h1.trans h)
        simp [h2]
      · simp [h1]
  · ext u v; simp
  · ext v u; simp
  · ext v₁ v₂
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
      add_zero, zero_add, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [ite_true]
      have hsum : (∑ x : E, if x.1.2 = v₁ then
            (if v₁ = x.1.2 then (1 : R) else 0) * M x.1.1 x.1.2 * M x.1.1 x.1.2 else 0) =
          ∑ e : E, if e.1.2 = v₁ then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e.1.2 = v₁
        · have hsq : M e.1.1 e.1.2 * M e.1.1 e.1.2 = 1 := by simpa [sq] using hM e.1 e.2
          rw [if_pos h, if_pos h, if_pos h.symm, one_mul, hsq]
        · rw [if_neg h, if_neg h]
      rw [hsum, Finset.sum_boole]
      congr 1
      rw [degV]
      refine Finset.card_bij (fun (e : E) _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.mpr ⟨e.2, he⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hev⟩
        exact ⟨⟨e, heE⟩, by simp [hev], rfl⟩
    · simp only [hv, ite_false]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : v₁ = e.1.2
      · have h2 : e.1.2 ≠ v₂ := fun h => hv (h1.trans h)
        simp [h2]
      · simp [h1]

/-- Exact determinant `det(1 + t • J_wt) = (1 - t^2)^|E|` over any commutative ring `R`. -/
lemma det_one_add_smul_reversalJ {U V R : Type*} [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V))
    (hM : ∀ e ∈ E, M e.1 e.2 ^ 2 = 1) (t : R) :
    (1 + t • reversalJ M E).det = (1 - t ^ 2) ^ E.card := by
  letI : Invertible (1 : Matrix E E R) := invertibleOne
  have hblk : (1 : Matrix (DirEdge E) (DirEdge E) R) + t • reversalJ M E =
      Matrix.fromBlocks
        (1 : Matrix E E R)
        (t • Matrix.diagonal fun e : E => M e.1.1 e.1.2)
        (t • Matrix.diagonal fun e : E => M e.1.1 e.1.2)
        (1 : Matrix E E R) := by
    unfold reversalJ
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp
  rw [hblk, Matrix.det_fromBlocks₁₁]
  have hd : (Matrix.diagonal fun e : E => M e.1.1 e.1.2) *
      (Matrix.diagonal fun e : E => M e.1.1 e.1.2) = (1 : Matrix E E R) :=
    diagonal_mul_self_eq_one (fun e => hM e.1 e.2)
  have hsq : (t • Matrix.diagonal fun e : E => M e.1.1 e.1.2) *
      (t • Matrix.diagonal fun e : E => M e.1.1 e.1.2) = (t ^ 2) • (1 : Matrix E E R) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hd, smul_smul, sq]
  rw [invOf_one, Matrix.mul_one, hsq, Matrix.det_one, one_mul]
  have hsub : (1 : Matrix E E R) - t ^ 2 • (1 : Matrix E E R) =
      (1 - t ^ 2) • (1 : Matrix E E R) := by
    rw [sub_smul, one_smul]
  rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe]

/-- **Theorem B (Part 1 — Exact Cleared-Denominator Signed Ihara–Bass Identity in `ℤ[X]`).**
For EVERY finite simple bipartite graph `G₀ = (U ⊔ V, E)` and arbitrary `±1` edge signs
`M : Matrix U V ℤ` supported on `E`,
`(1 - X²)^(|U| + |V|) det(I - X B) = (1 - X²)^|E| det(I - X A + X²(D₀ - I))` in `ℤ[X]`. -/
theorem signed_ihara_bass_poly {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (M : Matrix U V ℤ) (E : Finset (U × V))
    (hM : ∀ e ∈ E, M e.1 e.2 ^ 2 = 1)
    (hSupp : ∀ u v, (u, v) ∉ E → M u v = 0) :
    (1 - X ^ 2 : ℤ[X]) ^ (Fintype.card U + Fintype.card V) *
        (1 - (X : ℤ[X]) • (hashimotoMatrix M E).map (Polynomial.C : ℤ →+* ℤ[X])).det =
      (1 - X ^ 2 : ℤ[X]) ^ E.card *
        (1 - (X : ℤ[X]) • (bipartiteAdj M).map (Polynomial.C : ℤ →+* ℤ[X]) +
          (X : ℤ[X]) ^ 2 • ((degMat (R := ℤ) E - 1).map (Polynomial.C : ℤ →+* ℤ[X]))).det := by
  -- Map into `RatFunc ℚ` where `1 - X^2` is nonzero and hence invertible.
  let fInt : ℤ →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.C.comp (Int.castRingHom ℚ))
  let fPoly : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hfPoly_inj : Function.Injective fPoly :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  apply hfPoly_inj
  let t : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) X
  have hfC : ∀ z : ℤ, fPoly (Polynomial.C z) = fInt z := fun z => by
    simp [fPoly, fInt]
  have hfX : fPoly X = t := by
    simp [fPoly, t]
  have ht : (1 - t ^ 2 : RatFunc ℚ) ≠ 0 := by
    have hpoly : (1 - X ^ 2 : ℚ[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (fun p => p.eval 0) h
      simp at h0
    have hmap : algebraMap ℚ[X] (RatFunc ℚ) (1 - X ^ 2) = 1 - t ^ 2 := by
      simp [t]
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ))
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hpoly
  -- Define mapped matrices over `RatFunc ℚ`
  let M' : Matrix U V (RatFunc ℚ) := M.map fInt
  have hM' : ∀ e ∈ E, M' e.1 e.2 ^ 2 = 1 := fun e he => by
    simp only [M', Matrix.map_apply, ← map_pow, hM e he, map_one]
  have hSupp' : ∀ u v, (u, v) ∉ E → M' u v = 0 := fun u v h => by
    simp only [M', Matrix.map_apply, hSupp u v h, map_zero]
  let B' := hashimotoMatrix M' E
  let A' := bipartiteAdj M'
  let L' := incL (R := RatFunc ℚ) E
  let R' := incR M' E
  let J' := reversalJ M' E
  let D' := degMat (R := RatFunc ℚ) E
  have hB' : B' = R' * L' - J' := (incR_mul_incL_sub_reversalJ M' E).symm
  have hA' : L' * R' = A' := incL_mul_incR M' E hSupp'
  have hJ2 : J' * J' = 1 := reversalJ_sq M' E hM'
  have hD' : L' * J' * R' = D' := incL_mul_reversalJ_mul_incR M' E hM'
  -- Key identity: `((1 - t^2)⁻¹ • (1 - t • J')) * (1 + t • J') = 1`
  let invJ : Matrix (DirEdge E) (DirEdge E) (RatFunc ℚ) := (1 - t ^ 2)⁻¹ • (1 - t • J')
  have hinv_left : invJ * (1 + t • J') = 1 := by
    change ((1 - t ^ 2)⁻¹ • (1 - t • J')) * (1 + t • J') = 1
    rw [Matrix.smul_mul]
    have hprod : (1 - t • J') * (1 + t • J') =
        (1 - t ^ 2) • (1 : Matrix (DirEdge E) (DirEdge E) (RatFunc ℚ)) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hJ2, smul_sub, smul_smul,
        sub_smul, one_smul, sq]
      abel
    rw [hprod, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hfac : (1 : Matrix (DirEdge E) (DirEdge E) (RatFunc ℚ)) - t • B' =
      (1 - (t • R') * (L' * invJ)) * (1 + t • J') := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hinv_left, Matrix.mul_one, hB', smul_sub]
    rw [Matrix.smul_mul]
    abel
  have hdet_eq : ((1 : Matrix (DirEdge E) (DirEdge E) (RatFunc ℚ)) - t • B').det =
      (1 - t ^ 2) ^ E.card * (1 - (L' * invJ) * (t • R')).det := by
    rw [hfac, Matrix.det_mul, det_one_add_smul_reversalJ M' E hM' t,
      Matrix.det_one_sub_mul_comm, mul_comm]
  have hinner : (1 : Matrix (U ⊕ V) (U ⊕ V) (RatFunc ℚ)) - (L' * invJ) * (t • R') =
      (1 - t ^ 2)⁻¹ • (1 - t • A' + t ^ 2 • (D' - 1)) := by
    have h1 : (L' * invJ) * (t • R') = (1 - t ^ 2)⁻¹ • (t • A' - t ^ 2 • D') := by
      change (L' * ((1 - t ^ 2)⁻¹ • (1 - t • J'))) * (t • R') = _
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm t (1 - t ^ 2)⁻¹]
      congr 1
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hA', hD', smul_sub, smul_smul, sq]
    rw [h1]
    have h2 : (1 : Matrix (U ⊕ V) (U ⊕ V) (RatFunc ℚ)) =
        (1 - t ^ 2)⁻¹ • ((1 - t ^ 2) • (1 : Matrix (U ⊕ V) (U ⊕ V) (RatFunc ℚ))) := by
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    conv_lhs => rw [h2]
    rw [← smul_sub]
    congr 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdet_inner : ((1 : Matrix (U ⊕ V) (U ⊕ V) (RatFunc ℚ)) - (L' * invJ) * (t • R')).det =
      ((1 - t ^ 2)⁻¹) ^ (Fintype.card U + Fintype.card V) *
        (1 - t • A' + t ^ 2 • (D' - 1)).det := by
    rw [hinner, Matrix.det_smul, Fintype.card_sum]
  have hmain : (1 - t ^ 2) ^ (Fintype.card U + Fintype.card V) * (1 - t • B').det =
      (1 - t ^ 2) ^ E.card * (1 - t • A' + t ^ 2 • (D' - 1)).det := by
    rw [hdet_eq, hdet_inner]
    have hcancel : (1 - t ^ 2) ^ (Fintype.card U + Fintype.card V) *
        ((1 - t ^ 2)⁻¹) ^ (Fintype.card U + Fintype.card V) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
    calc
      (1 - t ^ 2) ^ (Fintype.card U + Fintype.card V) *
          ((1 - t ^ 2) ^ E.card *
            (((1 - t ^ 2)⁻¹) ^ (Fintype.card U + Fintype.card V) *
              (1 - t • A' + t ^ 2 • (D' - 1)).det))
        = (1 - t ^ 2) ^ E.card *
            ((1 - t ^ 2) ^ (Fintype.card U + Fintype.card V) *
              ((1 - t ^ 2)⁻¹) ^ (Fintype.card U + Fintype.card V)) *
            (1 - t • A' + t ^ 2 • (D' - 1)).det := by ring
      _ = (1 - t ^ 2) ^ E.card * (1 - t • A' + t ^ 2 • (D' - 1)).det := by
            rw [hcancel, mul_one]
  -- Identify `fPoly` of LHS and RHS with `hmain`
  have hmapB : fPoly.mapMatrix (1 - (X : ℤ[X]) • (hashimotoMatrix M E).map (Polynomial.C : ℤ →+* ℤ[X])) =
      1 - t • B' := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, map_sub, map_mul, smul_eq_mul, hfX]
    congr 1
    · split_ifs <;> simp
    · congr 1
      rcases i with e₁ | e₁ <;> rcases j with e₂ | e₂ <;>
        simp [B', M', hashimotoMatrix, Matrix.fromBlocks] <;>
        split_ifs <;> simp
  have hmapA : fPoly.mapMatrix (1 - (X : ℤ[X]) • (bipartiteAdj M).map (Polynomial.C : ℤ →+* ℤ[X]) +
      (X : ℤ[X]) ^ 2 • ((degMat (R := ℤ) E - 1).map (Polynomial.C : ℤ →+* ℤ[X]))) =
      1 - t • A' + t ^ 2 • (D' - 1) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, map_add, map_sub, map_mul, map_pow, smul_eq_mul, hfX]
    congr 1
    · congr 1
      · split_ifs <;> simp
      · congr 1
        rcases i with u₁ | v₁ <;> rcases j with u₂ | v₂ <;>
          simp [A', M', bipartiteAdj, Matrix.fromBlocks]
    · congr 1
      congr 1
      · rcases i with u₁ | v₁ <;> rcases j with u₂ | v₂ <;>
          simp [D', degMat, Matrix.fromBlocks, Matrix.diagonal_apply] <;>
          split_ifs <;> simp
      · split_ifs <;> simp
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_pow, hfX,
    RingHom.map_det, RingHom.map_det, hmapB, hmapA]
  exact hmain

/-! ## Section 3: Exact Closed-Form `Tr(B^2)` and `Tr(B^4)` Formulas & Chebyshev Collapse -/

/-- **Theorem B (Part 2a — Exact `Tr(B^2) = 0`).**
No non-backtracking walk of length 2 can close on a simple bipartite graph. -/
theorem hashimoto_trace_sq {U V R : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CommRing R]
    (M : Matrix U V R) (E : Finset (U × V)) :
    Matrix.trace (hashimotoMatrix M E ^ 2) = 0 := by
  rw [sq, hashimotoMatrix, Matrix.fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  have h1 : Matrix.trace
      ((Matrix.of fun e₁ e₂ : E =>
          if e₁.1.2 = e₂.1.2 ∧ e₁.1.1 ≠ e₂.1.1 then M e₁.1.1 e₁.1.2 else 0) *
        (Matrix.of fun e₁ e₂ : E =>
          if e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 then M e₁.1.1 e₁.1.2 else 0)) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
    by_cases h : e₁.1.2 = e₂.1.2 ∧ e₁.1.1 ≠ e₂.1.1
    · have h2 : ¬(e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2) := fun hc => h.2 hc.1.symm
      simp [h2]
    · simp [h]
  have h2 : Matrix.trace
      ((Matrix.of fun e₁ e₂ : E =>
          if e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 then M e₁.1.1 e₁.1.2 else 0) *
        (Matrix.of fun e₁ e₂ : E =>
          if e₁.1.2 = e₂.1.2 ∧ e₁.1.1 ≠ e₂.1.1 then M e₁.1.1 e₁.1.2 else 0)) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
    by_cases h : e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2
    · have h2 : ¬(e₂.1.2 = e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1) := fun hc => h.2 hc.1.symm
      simp [h2]
    · simp [h]
  rw [h1, h2, add_zero]

/-- **Theorem B (Part 2b — Exact 4-Cycle Trace Identity on Any Signed Bipartite Graph).**
`Tr(B^4) = 2 Tr((M Mᵀ)^2) - 2 ∑ u, deg(u)^2 - 2 ∑ v, deg(v)^2 + 2 |E|`. -/
theorem hashimoto_trace_pow_four {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (M : Matrix U V ℤ) (E : Finset (U × V))
    (hM : ∀ e ∈ E, M e.1 e.2 ^ 2 = 1)
    (hSupp : ∀ u v, (u, v) ∉ E → M u v = 0) :
    Matrix.trace (hashimotoMatrix M E ^ 4) =
      2 * Matrix.trace ((M * Mᵀ) ^ 2) -
        2 * ∑ u : U, (degU E u : ℤ) ^ 2 -
        2 * ∑ v : V, (degV E v : ℤ) ^ 2 +
        2 * (E.card : ℤ) := by
  let B₁ : Matrix E E ℤ := Matrix.of fun e₁ e₂ =>
    if e₁.1.2 = e₂.1.2 ∧ e₁.1.1 ≠ e₂.1.1 then M e₁.1.1 e₁.1.2 else 0
  let B₂ : Matrix E E ℤ := Matrix.of fun e₁ e₂ =>
    if e₁.1.1 = e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 then M e₁.1.1 e₁.1.2 else 0
  have hB4 : hashimotoMatrix M E ^ 4 =
      Matrix.fromBlocks ((B₁ * B₂) * (B₁ * B₂)) 0 0 ((B₂ * B₁) * (B₂ * B₁)) := by
    have h2 : hashimotoMatrix M E ^ 2 = Matrix.fromBlocks (B₁ * B₂) 0 0 (B₂ * B₁) := by
      rw [sq, hashimotoMatrix, Matrix.fromBlocks_multiply]
      simp [B₁, B₂]
    calc
      hashimotoMatrix M E ^ 4 = (hashimotoMatrix M E ^ 2) * (hashimotoMatrix M E ^ 2) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      _ = Matrix.fromBlocks ((B₁ * B₂) * (B₁ * B₂)) 0 0 ((B₂ * B₁) * (B₂ * B₁)) := by
        rw [h2, Matrix.fromBlocks_multiply]; simp
  have htr_eq : Matrix.trace ((B₂ * B₁) * (B₂ * B₁)) = Matrix.trace ((B₁ * B₂) * (B₁ * B₂)) := by
    calc
      Matrix.trace ((B₂ * B₁) * (B₂ * B₁))
        = Matrix.trace (B₂ * (B₁ * B₂ * B₁)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((B₁ * B₂ * B₁) * B₂) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B₁ * B₂) * (B₁ * B₂)) := by simp [Matrix.mul_assoc]
  rw [hB4, trace_fromBlocks, htr_eq]
  -- Compute `Tr((B₁ * B₂)^2)` explicitly as the sum over non-backtracking 4-cycles
  have hnb : Matrix.trace ((B₁ * B₂) * (B₁ * B₂)) =
      ∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ else 0 := by
    -- Expand `Tr(B₁ * B₂ * B₁ * B₂)` over `e₁, e₂, e₃, e₄ : E`
    have hexp : Matrix.trace ((B₁ * B₂) * (B₁ * B₂)) =
        ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E,
          B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      trans (∑ e₃ : E, ∑ e₂ : E, ∑ e₄ : E,
          B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁)
      · refine Finset.sum_congr rfl fun e₃ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₄ _ => by ring
      · rw [Finset.sum_comm]
    rw [hexp]
    -- Collapse `e₁ = (u₁,v₁), e₂ = (u₂,v₁), e₃ = (u₂,v₂), e₄ = (u₁,v₂)`
    have hinner : ∀ u₁ : U, ∀ v₁ : V, ∀ u₂ : U, ∀ v₂ : V,
        (if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ else 0) =
        ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E,
          if e₁.1 = (u₁, v₁) ∧ e₂.1 = (u₂, v₁) ∧ e₃.1 = (u₂, v₂) ∧ e₄.1 = (u₁, v₂) then
            B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁
          else 0 := by
      intro u₁ v₁ u₂ v₂
      by_cases h1 : (u₁, v₁) ∈ E <;> by_cases h2 : (u₂, v₁) ∈ E <;>
        by_cases h3 : (u₂, v₂) ∈ E <;> by_cases h4 : (u₁, v₂) ∈ E
      · rw [Finset.sum_eq_single (⟨(u₁, v₁), h1⟩ : E),
            Finset.sum_eq_single (⟨(u₂, v₁), h2⟩ : E),
            Finset.sum_eq_single (⟨(u₂, v₂), h3⟩ : E),
            Finset.sum_eq_single (⟨(u₁, v₂), h4⟩ : E)]
        · by_cases hne : u₁ ≠ u₂ ∧ v₁ ≠ v₂
          · simp [B₁, B₂, hne, Ne.symm hne.1, Ne.symm hne.2]
          · simp only [hne, ite_false, true_and, ite_true]
            by_cases hu : u₁ = u₂
            · simp [B₁, hu]
            · have hv : v₁ = v₂ := by tauto
              simp [B₂, hv]
        · intro e _ hne
          simp [show e.1 ≠ (u₁, v₂) from fun h => hne (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro e _ hne
          refine Finset.sum_eq_zero fun _ _ => ?_
          simp [show e.1 ≠ (u₂, v₂) from fun h => hne (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro e _ hne
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [show e.1 ≠ (u₂, v₁) from fun h => hne (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro e _ hne
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ?_
          simp [show e.1 ≠ (u₁, v₁) from fun h => hne (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      all_goals
        have hzero_l : (if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ else 0) = 0 := by
          split_ifs
          · first
            | (rw [hSupp u₁ v₁ h1]; ring)
            | (rw [hSupp u₂ v₁ h2]; ring)
            | (rw [hSupp u₂ v₂ h3]; ring)
            | (rw [hSupp u₁ v₂ h4]; ring)
          · rfl
        rw [hzero_l]
        symm
        refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ =>
          Finset.sum_eq_zero fun e₃ _ => Finset.sum_eq_zero fun e₄ _ => ?_
        split_ifs with hc
        · exfalso
          rcases hc with ⟨hc1, hc2, hc3, hc4⟩
          first
          | exact h1 (hc1 ▸ e₁.2)
          | exact h2 (hc2 ▸ e₂.2)
          | exact h3 (hc3 ▸ e₃.2)
          | exact h4 (hc4 ▸ e₄.2)
        · rfl
    simp_rw [hinner]
    -- Swap sums and collapse the unique `(u₁, v₁, u₂, v₂)` for each `(e₁, e₂, e₃, e₄)`
    symm
    calc
      (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
          ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E,
            if e₁.1 = (u₁, v₁) ∧ e₂.1 = (u₂, v₁) ∧ e₃.1 = (u₂, v₂) ∧ e₄.1 = (u₁, v₂) then
              B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁ else 0)
        = ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E,
            ∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
              if e₁.1 = (u₁, v₁) ∧ e₂.1 = (u₂, v₁) ∧ e₃.1 = (u₂, v₂) ∧ e₄.1 = (u₁, v₂) then
                B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁ else 0 := by
          -- Swap the 4 outer sums (`U, V, U, V`) past the 4 inner sums (`E, E, E, E`)
          have swapU : ∀ (g : U → E → E → E → E → ℤ),
              (∑ a : U, ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E, g a e₁ e₂ e₃ e₄) =
              ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E, ∑ a : U, g a e₁ e₂ e₃ e₄ := by
            intro g
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₃ _ => Finset.sum_comm
          have swapV : ∀ (g : V → E → E → E → E → ℤ),
              (∑ a : V, ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E, g a e₁ e₂ e₃ e₄) =
              ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E, ∑ a : V, g a e₁ e₂ e₃ e₄ := by
            intro g
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₃ _ => Finset.sum_comm
          simp_rw [swapV, swapU]
          simp_rw [swapV, swapU]
      _ = ∑ e₁ : E, ∑ e₂ : E, ∑ e₃ : E, ∑ e₄ : E,
            B₁ e₁ e₂ * B₂ e₂ e₃ * B₁ e₃ e₄ * B₂ e₄ e₁ := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
            Finset.sum_congr rfl fun e₃ _ => Finset.sum_congr rfl fun e₄ _ => ?_
          rw [Finset.sum_eq_single e₁.1.1, Finset.sum_eq_single e₁.1.2,
              Finset.sum_eq_single e₂.1.1, Finset.sum_eq_single e₃.1.2]
          · by_cases hc : e₁.1.2 = e₂.1.2 ∧ e₂.1.1 = e₃.1.1 ∧ e₃.1.2 = e₄.1.2 ∧ e₄.1.1 = e₁.1.1
            · rcases hc with ⟨c1, c2, c3, c4⟩
              have hcond : e₁.1 = (e₁.1.1, e₁.1.2) ∧ e₂.1 = (e₂.1.1, e₁.1.2) ∧
                  e₃.1 = (e₂.1.1, e₃.1.2) ∧ e₄.1 = (e₁.1.1, e₃.1.2) :=
                ⟨rfl, Prod.ext rfl c1.symm, Prod.ext c2.symm rfl, Prod.ext c4 c3.symm⟩
              rw [if_pos hcond]
            · split_ifs with hcond
              · exfalso
                rcases hcond with ⟨_, h2, h3, h4⟩
                apply hc
                have hc1 : e₁.1.2 = e₂.1.2 := by simpa using (congrArg Prod.snd h2).symm
                have hc2 : e₂.1.1 = e₃.1.1 := by simpa using (congrArg Prod.fst h3).symm
                have hc3 : e₃.1.2 = e₄.1.2 := by simpa using (congrArg Prod.snd h4).symm
                have hc4 : e₄.1.1 = e₁.1.1 := by simpa using congrArg Prod.fst h4
                exact ⟨hc1, hc2, hc3, hc4⟩
              · by_cases c1 : e₁.1.2 = e₂.1.2
                · by_cases c2 : e₂.1.1 = e₃.1.1
                  · by_cases c3 : e₃.1.2 = e₄.1.2
                    · have c4 : e₄.1.1 ≠ e₁.1.1 := by tauto
                      simp [B₂, c4]
                    · simp [B₁, c3]
                  · simp [B₂, c2]
                · simp [B₁, c1]
          · intro x _ hx
            split_ifs with hcond
            · exfalso; exact hx (congrArg Prod.snd hcond.2.2.1).symm
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            refine Finset.sum_eq_zero fun _ _ => ?_
            split_ifs with hcond
            · exfalso; exact hx (congrArg Prod.fst hcond.2.1).symm
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
            split_ifs with hcond
            · exfalso; exact hx (congrArg Prod.snd hcond.1).symm
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => ?_
            split_ifs with hcond
            · exfalso; exact hx (congrArg Prod.fst hcond.1).symm
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
  -- Inclusion-exclusion on `(u₁ ≠ u₂ ∧ v₁ ≠ v₂)`
  have hie : (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ else 0) =
      (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V, M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂) -
      (∑ u : U, ∑ v₁ : V, ∑ v₂ : V, M u v₁ ^ 2 * M u v₂ ^ 2) -
      (∑ v : V, ∑ u₁ : U, ∑ u₂ : U, M u₁ v ^ 2 * M u₂ v ^ 2) +
      (∑ u : U, ∑ v : V, M u v ^ 4) := by
    have hpt : ∀ u₁ u₂ : U, ∀ v₁ v₂ : V,
        (if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ else 0) =
          M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂ -
          (if u₁ = u₂ then M u₁ v₁ ^ 2 * M u₁ v₂ ^ 2 else 0) -
          (if v₁ = v₂ then M u₁ v₁ ^ 2 * M u₂ v₁ ^ 2 else 0) +
          (if u₁ = u₂ ∧ v₁ = v₂ then M u₁ v₁ ^ 4 else 0) := by
      intro u₁ u₂ v₁ v₂
      by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
      · subst hu; subst hv; simp; ring
      · subst hu; simp [hv]; ring
      · subst hv; simp [hu]; ring
      · simp [hu, hv]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdiagU : (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        if u₁ = u₂ then M u₁ v₁ ^ 2 * M u₁ v₂ ^ 2 else 0) =
        ∑ u : U, ∑ v₁ : V, ∑ v₂ : V, M u v₁ ^ 2 * M u v₂ ^ 2 := by
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · simp
      · intro u₂ _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiagV : (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        if v₁ = v₂ then M u₁ v₁ ^ 2 * M u₂ v₁ ^ 2 else 0) =
        ∑ v : V, ∑ u₁ : U, ∑ u₂ : U, M u₁ v ^ 2 * M u₂ v ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => ?_
      simp
    have hdiagUV : (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        if u₁ = u₂ ∧ v₁ = v₂ then M u₁ v₁ ^ 4 else 0) =
        ∑ u : U, ∑ v : V, M u v ^ 4 := by
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · rw [Finset.sum_eq_single v₁]
        · simp
        · intro v₂ _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u₂ _ hu
        refine Finset.sum_eq_zero fun v₂ _ => ?_
        simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiagU, hdiagV, hdiagUV]
  -- Identify the four terms with `Tr((M Mᵀ)^2)`, `∑ degU^2`, `∑ degV^2`, and `|E|`
  have hsqM : ∀ u v, M u v ^ 2 = if (u, v) ∈ E then (1 : ℤ) else 0 := by
    intro u v
    by_cases h : (u, v) ∈ E
    · simp [h, hM (u, v) h]
    · simp [h, hSupp u v h]
  have hT2 : (∑ u₁ : U, ∑ v₁ : V, ∑ u₂ : U, ∑ v₂ : V,
        M u₁ v₁ * M u₂ v₁ * M u₂ v₂ * M u₁ v₂) = Matrix.trace ((M * Mᵀ) ^ 2) := by
    rw [sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    ring
  have hU2 : (∑ u : U, ∑ v₁ : V, ∑ v₂ : V, M u v₁ ^ 2 * M u v₂ ^ 2) =
      ∑ u : U, (degU E u : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    congr 1
    simp_rw [hsqM]
    rw [Finset.sum_boole]
    congr 1
    rw [degU]
    refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [Finset.mem_filter, hv]
    · intro v₁ _ v₂ _ h; exact congrArg Prod.snd h
    · intro e he
      simp only [Finset.mem_filter] at he
      exact ⟨e.2, by simp [← he.2, he.1], Prod.ext he.2.symm rfl⟩
  have hV2 : (∑ v : V, ∑ u₁ : U, ∑ u₂ : U, M u₁ v ^ 2 * M u₂ v ^ 2) =
      ∑ v : V, (degV E v : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    congr 1
    simp_rw [hsqM]
    rw [Finset.sum_boole]
    congr 1
    rw [degV]
    refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [Finset.mem_filter, hu]
    · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
    · intro e he
      simp only [Finset.mem_filter] at he
      exact ⟨e.1, by simp [← he.2, he.1], Prod.ext rfl he.2.symm⟩
  have hE : (∑ u : U, ∑ v : V, M u v ^ 4) = (E.card : ℤ) := by
    have h4 : ∀ u v, M u v ^ 4 = if (u, v) ∈ E then (1 : ℤ) else 0 := fun u v => by
      have : M u v ^ 4 = (M u v ^ 2) ^ 2 := by ring
      rw [this, hsqM]
      split_ifs <;> norm_num
    simp_rw [h4, ← Fintype.sum_prod_type', Finset.sum_boole]
    exact congrArg (Nat.cast : ℕ → ℤ) (congrArg Finset.card (by ext x; simp))
  rw [hnb, hie, hT2, hU2, hV2, hE]
  ring

/-- Chebyshev power-sum polynomial `p_r(a, b, x)` of Theorem B Part 3:
`p_0 = 2`, `p_1 = x - a`, `p_{r+2} = (x - a) p_{r+1} - b p_r`. -/
noncomputable def chebPoly (a b : ℤ) : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X - C a
  | r + 2 => (X - C a) * chebPoly a b (r + 1) - C b * chebPoly a b r

/-- Explicit Theorem B Eq. (4.5) trace polynomial in `(m, n)` and Gram traces `T : ℕ → ℤ`. -/
noncomputable def chebTraceFormula (r : ℕ) (m n : ℕ) (T : ℕ → ℤ) : ℤ :=
  let k : ℤ := (min m n : ℤ)
  let a : ℤ := (m : ℤ) + (n : ℤ) - 2
  let b : ℤ := ((m : ℤ) - 1) * ((n : ℤ) - 1)
  let p := chebPoly a b r
  2 * ((m : ℤ) * (n : ℤ) - (m : ℤ) - (n : ℤ)) +
    2 * |(m : ℤ) - (n : ℤ)| * (-(k - 1)) ^ r +
    2 * k * p.coeff 0 +
    2 * ∑ j ∈ Finset.Icc 1 r, p.coeff j * T j

/-- Exact verification that Eq. (4.5) at `r = 1` equals `0 = Tr(B^2)` on `K_{m,n}` (with `T₁ = mn`). -/
theorem chebTraceFormula_one (m n : ℕ) :
    chebTraceFormula 1 m n (fun _ => (m : ℤ) * (n : ℤ)) = 0 := by
  unfold chebTraceFormula chebPoly
  dsimp only
  simp only [Finset.Icc_self, Finset.sum_singleton, coeff_sub, coeff_X, coeff_C]
  rcases le_total m n with h | h
  · have hle : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr h
    have hmin : min (m : ℤ) (n : ℤ) = (m : ℤ) := min_eq_left hle
    have habs : |(m : ℤ) - (n : ℤ)| = (n : ℤ) - (m : ℤ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hmin, habs]; norm_num; ring
  · have hle : (n : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr h
    have hmin : min (m : ℤ) (n : ℤ) = (n : ℤ) := min_eq_right hle
    have habs : |(m : ℤ) - (n : ℤ)| = (m : ℤ) - (n : ℤ) := by
      rw [abs_of_nonneg (by linarith)]
    rw [hmin, habs]; norm_num; ring

/-- Exact verification that Eq. (4.5) at `r = 2` equals `2 T₂ - 2 m n² - 2 n m² + 2 m n = Tr(B^4)`
on `K_{m,n}` (with `T₁ = mn`). -/
theorem chebTraceFormula_two (m n : ℕ) (T₂ : ℤ) :
    chebTraceFormula 2 m n (fun j => if j = 1 then (m : ℤ) * (n : ℤ) else T₂) =
      2 * T₂ - 2 * (m : ℤ) * (n : ℤ) ^ 2 - 2 * (n : ℤ) * (m : ℤ) ^ 2 +
        2 * (m : ℤ) * (n : ℤ) := by
  unfold chebTraceFormula
  dsimp only
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hp2 : ∀ a b : ℤ, chebPoly a b 2 = X ^ 2 - C (2 * a) * X + C (a ^ 2 - 2 * b) := by
    intro a b
    simp only [chebPoly, map_mul, map_sub, map_pow, map_ofNat]
    ring
  rw [hp2]
  have hc0 : ∀ a b : ℤ, (X ^ 2 - C (2 * a) * X + C (a ^ 2 - 2 * b)).coeff 0 = a ^ 2 - 2 * b := by
    intro a b; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc1 : ∀ a b : ℤ, (X ^ 2 - C (2 * a) * X + C (a ^ 2 - 2 * b)).coeff 1 = -(2 * a) := by
    intro a b; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc2 : ∀ a b : ℤ, (X ^ 2 - C (2 * a) * X + C (a ^ 2 - 2 * b)).coeff 2 = 1 := by
    intro a b; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hc0, hc1, hc2]
  simp only [ite_true, show (2 : ℕ) ≠ 1 by decide, ite_false]
  rcases le_total m n with h | h
  · have hle : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr h
    have hmin : min (m : ℤ) (n : ℤ) = (m : ℤ) := min_eq_left hle
    have habs : |(m : ℤ) - (n : ℤ)| = (n : ℤ) - (m : ℤ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hmin, habs]; ring
  · have hle : (n : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr h
    have hmin : min (m : ℤ) (n : ℤ) = (n : ℤ) := min_eq_right hle
    have habs : |(m : ℤ) - (n : ℤ)| = (m : ℤ) - (n : ℤ) := by
      rw [abs_of_nonneg (by linarith)]
    rw [hmin, habs]; ring

/-- On complete bipartite `K_{m,n}` (`E = Finset.univ`), `Tr(B^4)` equals `chebTraceFormula 2`. -/
theorem complete_bipartite_trace_pow_four {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (M : Matrix U V ℤ) (hM : ∀ u v, M u v ^ 2 = 1) :
    Matrix.trace (hashimotoMatrix M Finset.univ ^ 4) =
      chebTraceFormula 2 (Fintype.card U) (Fintype.card V)
        (fun j => if j = 1 then (Fintype.card U : ℤ) * (Fintype.card V : ℤ)
                  else Matrix.trace ((M * Mᵀ) ^ 2)) := by
  rw [hashimoto_trace_pow_four M Finset.univ (fun e _ => hM e.1 e.2) (fun _ _ h => absurd (Finset.mem_univ _) h)]
  rw [chebTraceFormula_two]
  have hdegU : ∀ u : U, degU (Finset.univ : Finset (U × V)) u = Fintype.card V := by
    intro u
    unfold degU
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e₁ h₁ e₂ h₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.trans h₂.symm) h
    · intro v _
      exact ⟨(u, v), by simp, rfl⟩
  have hdegV : ∀ v : V, degV (Finset.univ : Finset (U × V)) v = Fintype.card U := by
    intro v
    unfold degV
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e₁ h₁ e₂ h₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext h (h₁.trans h₂.symm)
    · intro u _
      exact ⟨(u, v), by simp, rfl⟩
  simp only [hdegU, hdegV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

/-! ## Section 4: `g_tower` and `f₈` Rank-1 Saturation & Sharpness Counterexamples -/

/-- Integer-valued Liouville function `λ(n) = (-1)^{Ω(n)}` on positive integers. -/
def liouvilleInt (n : ℕ) : ℤ := (-1) ^ n.primeFactorsList.length

lemma liouvilleInt_sq (n : ℕ) : liouvilleInt n ^ 2 = 1 := by
  unfold liouvilleInt
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma liouvilleInt_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouvilleInt (a * b) = liouvilleInt a * liouvilleInt b := by
  unfold liouvilleInt
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append, pow_add]

lemma liouvilleInt_prime {p : ℕ} (hp : p.Prime) : liouvilleInt p = -1 := by
  simp [liouvilleInt, Nat.primeFactorsList_prime hp]

lemma liouvilleInt_prime_pow {p k : ℕ} (hp : p.Prime) : liouvilleInt (p ^ k) = (-1) ^ k := by
  induction k with
  | zero => simp [liouvilleInt]
  | succ k ih =>
    rw [pow_succ, liouvilleInt_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih,
      liouvilleInt_prime hp, pow_succ]

/-- The exact `2`-multiplicative tower adversary `g_tower(m) := λ(2^{⌊log₂ m⌋ + 1} - m)`. -/
def gTower (m : ℕ) : ℤ := liouvilleInt (2 ^ (Nat.log 2 m + 1) - m)

/-- `g_tower` is strictly `2`-multiplicative: `g_tower(2m) = -g_tower(m)` for every `m ≥ 1`. -/
theorem gTower_two_mul {m : ℕ} (hm : 1 ≤ m) :
    gTower (2 * m) = -gTower m := by
  unfold gTower
  have hlog : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  rw [hlog]
  have hsub : 2 ^ (Nat.log 2 m + 1 + 1) - 2 * m = 2 * (2 ^ (Nat.log 2 m + 1) - m) := by
    rw [pow_succ', Nat.mul_sub_left_distrib]
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  rw [hsub, liouvilleInt_mul (by norm_num) (by omega), liouvilleInt_prime Nat.prime_two]
  ring

/-- **Theorem B (Part 4b — Exact Matrix Rank-1 Saturation on `4 U₀ V₀ ≤ 2^(k-1)`).** -/
theorem gTower_rank_one_box {k U₀ V₀ u v : ℕ} (hk : 2 ≤ k)
    (hbound : 4 * U₀ * V₀ ≤ 2 ^ (k - 1))
    (hu_lo : 1 ≤ u) (hu_hi : u < 2 * U₀)
    (hv_lo : 1 ≤ v) (hv_hi : v < 2 * V₀) :
    gTower (2 ^ k - u * v) = liouvilleInt u * liouvilleInt v := by
  have huv_lt : u * v < 2 ^ (k - 1) := by
    have h1 : u * v < (2 * U₀) * (2 * V₀) := Nat.mul_lt_mul_of_lt_of_lt hu_hi hv_hi
    have h2 : (2 * U₀) * (2 * V₀) = 4 * U₀ * V₀ := by ring
    omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm_lo : 2 ^ (k - 1) ≤ 2 ^ k - u * v := by omega
  have hm_hi : 2 ^ k - u * v < 2 ^ k := by
    have huv_pos : 0 < u * v := Nat.mul_pos (by omega) (by omega)
    omega
  have hlog : Nat.log 2 (2 ^ k - u * v) = k - 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr
        (by simpa [show k - 1 + 1 = k by omega] using hm_hi))
    · exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hm_lo
  unfold gTower
  rw [hlog, show k - 1 + 1 = k by omega, Nat.sub_sub_self (by omega)]
  exact liouvilleInt_mul (by omega) (by omega)

/-- **Theorem B (Part 4b — Exact `Tr((M Mᵀ)^r) = (mn)^r` Saturation of `g_tower`).** -/
theorem gTower_box_trace_saturation {k U₀ V₀ : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (uVal : U → ℕ) (vVal : V → ℕ)
    (hk : 2 ≤ k) (hbound : 4 * U₀ * V₀ ≤ 2 ^ (k - 1))
    (hU : ∀ i, 1 ≤ uVal i ∧ uVal i < 2 * U₀)
    (hV : ∀ j, 1 ≤ vVal j ∧ vVal j < 2 * V₀) (r : ℕ) (hr : 1 ≤ r) :
    let M : Matrix U V ℤ := Matrix.of fun i j => gTower (2 ^ k - uVal i * vVal j)
    Matrix.trace ((M * Mᵀ) ^ r) = ((Fintype.card U : ℤ) * (Fintype.card V : ℤ)) ^ r := by
  intro M
  let J : Matrix U V ℤ := Matrix.of fun _ _ => 1
  have hM : M = gaugeTwist J (fun i => liouvilleInt (uVal i)) (fun j => liouvilleInt (vVal j)) := by
    ext i j
    simp only [M, J, gaugeTwist, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      mul_one]
    exact gTower_rank_one_box hk hbound (hU i).1 (hU i).2 (hV j).1 (hV j).2
  rw [hM, gaugeTwist_trace_gram_pow J (fun i => liouvilleInt_sq _) (fun j => liouvilleInt_sq _) r]
  have hJJt : J * Jᵀ = (Fintype.card V : ℤ) • Matrix.of (fun (_ _ : U) => (1 : ℤ)) := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hpow : ∀ s : ℕ, 1 ≤ s →
      (J * Jᵀ) ^ s =
        ((Fintype.card U : ℤ) ^ (s - 1) * (Fintype.card V : ℤ) ^ s) •
          Matrix.of (fun (_ _ : U) => (1 : ℤ)) := by
    intro s hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    induction t with
    | zero => simpa using hJJt
    | succ t ih =>
      rw [pow_succ, ih (by omega), hJJt, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h11 : Matrix.of (fun (_ _ : U) => (1 : ℤ)) * Matrix.of (fun (_ _ : U) => (1 : ℤ)) =
          (Fintype.card U : ℤ) • Matrix.of (fun (_ _ : U) => (1 : ℤ)) := by
        ext i j; simp [Matrix.mul_apply]
      rw [h11, smul_smul]
      congr 1
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
  rw [hpow r hr, Matrix.trace_smul, smul_eq_mul]
  have htr1 : Matrix.trace (Matrix.of (fun (_ _ : U) => (1 : ℤ))) = (Fintype.card U : ℤ) := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr1, mul_pow]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

/-- **Theorem B (Part 4c — Exact 3-Tensor Rank-1 Saturation on `8 A B V ≤ 2^(k-1)`).** -/
theorem gTower_rank_one_3tensor {k A B V a b v : ℕ} (hk : 2 ≤ k)
    (hbound : 8 * A * B * V ≤ 2 ^ (k - 1))
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 2 * A)
    (hb_lo : 1 ≤ b) (hb_hi : b ≤ 2 * B)
    (hv_lo : 1 ≤ v) (hv_hi : v ≤ 2 * V) :
    gTower (2 ^ k - a * b * v) = liouvilleInt a * liouvilleInt b * liouvilleInt v := by
  have habv_le : a * b * v ≤ 2 ^ (k - 1) := by
    have h1 : a * b ≤ (2 * A) * (2 * B) := Nat.mul_le_mul ha_hi hb_hi
    have h2 : a * b * v ≤ ((2 * A) * (2 * B)) * (2 * V) := Nat.mul_le_mul h1 hv_hi
    have h3 : ((2 * A) * (2 * B)) * (2 * V) = 8 * A * B * V := by ring
    omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have habv_pos : 0 < a * b * v := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hm_lo : 2 ^ (k - 1) ≤ 2 ^ k - a * b * v := by omega
  have hm_hi : 2 ^ k - a * b * v < 2 ^ k := by omega
  have hlog : Nat.log 2 (2 ^ k - a * b * v) = k - 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr
        (by simpa [show k - 1 + 1 = k by omega] using hm_hi))
    · exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hm_lo
  unfold gTower
  rw [hlog, show k - 1 + 1 = k by omega, Nat.sub_sub_self (by omega),
    liouvilleInt_mul (by positivity) (by omega), liouvilleInt_mul (by omega) (by omega)]

/-- **Sharpness counterexample for `4 U₀ V₀ ≤ 2^(k-1)`** (`k = 16`, `U₀ = 64`, `V₀ = 256`):
`U₀ V₀ = 2^14 ≤ 2^15`, yet `(u, v) = (100, 328) ∈ [64, 128) × [256, 512)` fails rank-1 factorization. -/
theorem gTower_box_sharpness_counterexample :
    64 * 256 ≤ 2 ^ 15 ∧
    (64 ≤ 100 ∧ 100 < 2 * 64) ∧
    (256 ≤ 328 ∧ 328 < 2 * 256) ∧
    gTower (2 ^ 16 - 100 * 328) ≠ liouvilleInt 100 * liouvilleInt 328 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog : Nat.log 2 (2 ^ 16 - 100 * 328) = 14 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num))
    · exact (Nat.le_log_iff_pow_le (by norm_num) (by norm_num)).mpr (by norm_num)
  have hgt : gTower (2 ^ 16 - 100 * 328) = -1 := by
    unfold gTower
    rw [hlog]
    have hval : 2 ^ (14 + 1) - (2 ^ 16 - 100 * 328) = 2 ^ 5 := by norm_num
    rw [hval, liouvilleInt_prime_pow Nat.prime_two]
    norm_num
  have h100 : liouvilleInt 100 = 1 := by
    rw [show (100 : ℕ) = 2 ^ 2 * 5 ^ 2 by norm_num,
      liouvilleInt_mul (by norm_num) (by norm_num),
      liouvilleInt_prime_pow Nat.prime_two, liouvilleInt_prime_pow Nat.prime_five]
    norm_num
  have h328 : liouvilleInt 328 = 1 := by
    have hp41 : Nat.Prime 41 := by norm_num
    rw [show (328 : ℕ) = 2 ^ 3 * 41 by norm_num,
      liouvilleInt_mul (by norm_num) (by norm_num),
      liouvilleInt_prime_pow Nat.prime_two, liouvilleInt_prime hp41]
    norm_num
  rw [hgt, h100, h328]
  norm_num

/-- **Sharpness counterexample for `8 A B V ≤ 2^(k-1)`** (`k = 10`, `(A, B, V) = (4, 4, 7)`):
`4 A B V = 448 ≤ 512 = 2^9`, yet `(a, b, v) = (5, 8, 14) ∈ (4, 8] × (4, 8] × (7, 14]` fails. -/
theorem gTower_3tensor_sharpness_counterexample :
    4 * 4 * 4 * 7 ≤ 2 ^ 9 ∧
    (4 < 5 ∧ 5 ≤ 2 * 4) ∧ (4 < 8 ∧ 8 ≤ 2 * 4) ∧ (7 < 14 ∧ 14 ≤ 2 * 7) ∧
    gTower (2 ^ 10 - 5 * 8 * 14) ≠ liouvilleInt 5 * liouvilleInt 8 * liouvilleInt 14 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog : Nat.log 2 (2 ^ 10 - 5 * 8 * 14) = 8 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num))
    · exact (Nat.le_log_iff_pow_le (by norm_num) (by norm_num)).mpr (by norm_num)
  have hgt : gTower (2 ^ 10 - 5 * 8 * 14) = -1 := by
    unfold gTower
    rw [hlog]
    have hval : 2 ^ (8 + 1) - (2 ^ 10 - 5 * 8 * 14) = 2 ^ 4 * 3 := by norm_num
    rw [hval, liouvilleInt_mul (by norm_num) (by norm_num),
      liouvilleInt_prime_pow Nat.prime_two, liouvilleInt_prime Nat.prime_three]
    norm_num
  have h5 : liouvilleInt 5 = -1 := liouvilleInt_prime Nat.prime_five
  have h8 : liouvilleInt 8 = -1 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, liouvilleInt_prime_pow Nat.prime_two]
    norm_num
  have h14 : liouvilleInt 14 = 1 := by
    have hp7 : Nat.Prime 7 := by norm_num
    rw [show (14 : ℕ) = 2 * 7 by norm_num]
    rw [liouvilleInt_mul (by norm_num) (by norm_num),
      liouvilleInt_prime Nat.prime_two, liouvilleInt_prime hp7]
    norm_num
  rw [hgt, h5, h8, h14]
  norm_num

/-- Real primitive even character `χ₈ = (2/·)` modulo `8`. -/
def chi8Int (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0
  else if n % 8 = 1 ∨ n % 8 = 7 then 1
  else -1

/-- Completely multiplicative adversary `f₈(m) = (-1)^{v₂(m)} χ₈(m_odd)`. -/
def f8Int (m : ℕ) : ℤ :=
  (-1) ^ (padicValNat 2 m) * chi8Int (m / 2 ^ (padicValNat 2 m))

/-- `f₈` achieves exact rank-1 saturation `f₈(2^k - uv) = f₈(u) f₈(v)` on all odd `(u, v)`
with `uv < 2^k` (`k ≥ 3`). -/
theorem f8Int_rank_one_odd {k u v : ℕ} (hk : 3 ≤ k)
    (hu : Odd u) (hv : Odd v) (huv : u * v < 2 ^ k) :
    f8Int (2 ^ k - u * v) = f8Int u * f8Int v := by
  have hdvd : 8 ∣ 2 ^ k := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.pow_dvd_pow 2 hk
  have huv_odd : Odd (u * v) := hu.mul hv
  have hdiff_odd : Odd (2 ^ k - u * v) := by
    rcases hdvd with ⟨q, hq⟩
    rcases huv_odd with ⟨t, ht⟩
    refine ⟨4 * q - t - 1, ?_⟩
    omega
  have hv2 : ∀ m, Odd m → padicValNat 2 m = 0 := fun m hm =>
    padicValNat.eq_zero_of_not_dvd (Nat.odd_iff.mp hm |> fun h => by omega)
  simp only [f8Int, hv2 _ hu, hv2 _ hv, hv2 _ hdiff_odd, pow_zero, Nat.div_one, one_mul]
  have hmod8 : (2 ^ k - u * v) % 8 = (8 - (u * v) % 8) % 8 := by
    rcases hdvd with ⟨q, hq⟩
    omega
  unfold chi8Int
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
  have hv2' : v % 2 = 1 := Nat.odd_iff.mp hv
  have hd2 : (2 ^ k - u * v) % 2 = 1 := Nat.odd_iff.mp hdiff_odd
  simp only [hu2, hv2', hd2, one_ne_zero, ↓reduceIte, hmod8]
  have hmul_mod : (u * v) % 8 = ((u % 8) * (v % 8)) % 8 := Nat.mul_mod u v 8
  rw [hmul_mod]
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hv8 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases hu8 with h | h | h | h <;> rcases hv8 with g | g | g | g <;> simp [h, g]

end GoldbachObstructionsII.SignedIharaBass
