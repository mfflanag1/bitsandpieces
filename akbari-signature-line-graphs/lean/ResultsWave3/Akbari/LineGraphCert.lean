import Mathlib
import ResultsWave3.Akbari.Inertia

/-!
# From an edge list and an integer certificate to the inertia of Mathlib's line graph

A graph is given by an edge list `E : Fin m → V × V` (`ofEdges E`). Three finite facts, checked
by `decide` on concrete data, say that `E` lists every edge exactly once; they give an
equivalence `Fin m ≃ (ofEdges E).edgeSet`. Under it, the adjacency matrix of Mathlib's
`SimpleGraph.lineGraph` becomes the explicit 0/1 matrix `lineAdjZ E`. An integer congruence
certificate `Pᵀ (lineAdjZ E) P = diagonal d`, checked by kernel evaluation, then determines the
inertia of the real adjacency matrix of the line graph via `Inertia.inertia_of_congruence`.
-/

open Matrix

namespace LineGraphCert

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple graph with edge list `E`. -/
def ofEdges {m : ℕ} (E : Fin m → V × V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => ∃ i, E i = (u, v))

instance {m : ℕ} (E : Fin m → V × V) : DecidableRel (ofEdges E).Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ ((∃ i, E i = (u, v)) ∨ ∃ i, E i = (v, u)))
    (by simp [ofEdges])

/-- Adjacency in a line graph is decidable for a finite vertex type. -/
instance lineGraphDecAdj (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj := fun e₁ e₂ =>
  decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V))
    SimpleGraph.lineGraph_adj_iff_exists.symm

/-- The explicit 0/1 adjacency matrix of the line graph of an edge list: two distinct listed
edges are adjacent when they share an endpoint. -/
def lineAdjZ {m : ℕ} (E : Fin m → V × V) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
  if i ≠ j ∧ ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2)
  then 1 else 0

/-- `E` lists every edge of `G` exactly once. -/
structure EdgeList {m : ℕ} (G : SimpleGraph V) (E : Fin m → V × V) : Prop where
  adj : ∀ i, G.Adj (E i).1 (E i).2
  inj : ∀ i j, s((E i).1, (E i).2) = s((E j).1, (E j).2) → i = j
  surj : ∀ a b, G.Adj a b → ∃ i, s((E i).1, (E i).2) = s(a, b)

variable {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {E : Fin m → V × V}

/-- The equivalence between list positions and edges. -/
noncomputable def EdgeList.equiv (h : EdgeList G E) : Fin m ≃ G.edgeSet :=
  Equiv.ofBijective (fun i => ⟨s((E i).1, (E i).2), (SimpleGraph.mem_edgeSet G).2 (h.adj i)⟩)
    ⟨fun i j hij => h.inj i j (congrArg Subtype.val hij), by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨i, hi⟩ := h.surj a b ((SimpleGraph.mem_edgeSet G).1 he)
        exact ⟨i, Subtype.ext hi⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem EdgeList.equiv_apply (h : EdgeList G E) (i : Fin m) :
    (h.equiv i : Sym2 V) = s((E i).1, (E i).2) := rfl

omit [DecidableEq V] in
theorem EdgeList.card_edgeSet (h : EdgeList G E) : Fintype.card G.edgeSet = m := by
  rw [← Fintype.card_congr h.equiv, Fintype.card_fin]

omit [DecidableRel G.Adj] in
/-- Under the equivalence, the real adjacency matrix of the line graph is `lineAdjZ E`. -/
theorem EdgeList.adjMatrix_submatrix (h : EdgeList G E) :
    (G.lineGraph.adjMatrix ℝ).submatrix h.equiv h.equiv = (lineAdjZ E).map (Int.castRingHom ℝ) := by
  ext i j
  simp only [submatrix_apply, SimpleGraph.adjMatrix_apply, map_apply, lineAdjZ, of_apply]
  have key : G.lineGraph.Adj (h.equiv i) (h.equiv j) ↔
      (i ≠ j ∧ ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨
        (E i).2 = (E j).2)) := by
    rw [SimpleGraph.lineGraph_adj_iff_exists, h.equiv_apply, h.equiv_apply,
      h.equiv.injective.ne_iff]
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨hne, v, h1, h2⟩
      refine ⟨hne, ?_⟩
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      rcases h with h | h | h | h
      · exact ⟨_, Or.inl rfl, Or.inl h⟩
      · exact ⟨_, Or.inl rfl, Or.inr h⟩
      · exact ⟨_, Or.inr rfl, Or.inl h⟩
      · exact ⟨_, Or.inr rfl, Or.inr h⟩
  by_cases hk : G.lineGraph.Adj (h.equiv i) (h.equiv j)
  · rw [if_pos hk, if_pos (key.1 hk)]; simp
  · rw [if_neg hk, if_neg (fun h' => hk (key.2 h'))]; simp

/-- Transport of a congruence certificate along the equivalence. -/
theorem EdgeList.transport (h : EdgeList G E) (P : Matrix (Fin m) (Fin m) ℤ) (d : Fin m → ℤ)
    (hcert : Pᵀ * lineAdjZ E * P = diagonal d) :
    ((P.map (Int.castRingHom ℝ)).submatrix h.equiv.symm id)ᵀ * G.lineGraph.adjMatrix ℝ *
      ((P.map (Int.castRingHom ℝ)).submatrix h.equiv.symm id) =
      diagonal (fun j => (d j : ℝ)) := by
  set Pr := P.map (Int.castRingHom ℝ)
  set AL := G.lineGraph.adjMatrix ℝ
  have hAL : AL = (AL.submatrix h.equiv h.equiv).submatrix h.equiv.symm h.equiv.symm := by
    simp
  have hreal : Prᵀ * (lineAdjZ E).map (Int.castRingHom ℝ) * Pr = diagonal (fun j => (d j : ℝ)) := by
    have := congrArg (fun M => M.map (Int.castRingHom ℝ)) hcert
    simp only [Matrix.map_mul, diagonal_map (map_zero (Int.castRingHom ℝ))] at this
    simpa [Pr, transpose_map] using this
  rw [transpose_submatrix, hAL, submatrix_mul_equiv _ _ _ h.equiv.symm _,
    submatrix_mul_equiv _ _ _ h.equiv.symm _, h.adjMatrix_submatrix, hreal]
  simp

/-- **Inertia of a line graph from a nondegenerate integer certificate.** -/
theorem EdgeList.inertia (h : EdgeList G E) (P : Matrix (Fin m) (Fin m) ℤ) (d : Fin m → ℤ)
    (hcert : Pᵀ * lineAdjZ E * P = diagonal d) (hd : ∀ j, d j ≠ 0) :
    let hA := G.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = Fintype.card {j // 0 < d j} ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = Fintype.card {j // d j < 0} := by
  intro hA
  have := Inertia.inertia_of_congruence hA _ _ (h.transport P d hcert)
    (by rw [Fintype.card_fin, h.card_edgeSet]) (fun j => by exact_mod_cast hd j)
  simpa using this

/-- **Inertia of a line graph from an invertible integer certificate** (zero entries allowed):
`Q P = P Q = k • 1` with `k ≠ 0`. -/
theorem EdgeList.inertia' (h : EdgeList G E) (P Q : Matrix (Fin m) (Fin m) ℤ) (d : Fin m → ℤ)
    (k : ℤ) (hk : k ≠ 0) (hcert : Pᵀ * lineAdjZ E * P = diagonal d)
    (hQP : Q * P = diagonal (fun _ => k)) (hPQ : P * Q = diagonal (fun _ => k)) :
    let hA := G.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = Fintype.card {j // 0 < d j} ∧
    Fintype.card {i // hA.eigenvalues i = 0} = Fintype.card {j // d j = 0} ∧
    Fintype.card {i // hA.eigenvalues i < 0} = Fintype.card {j // d j < 0} := by
  intro hA
  set Pr := P.map (Int.castRingHom ℝ)
  set Qr : Matrix (Fin m) (Fin m) ℝ := ((k : ℝ)⁻¹) • Q.map (Int.castRingHom ℝ)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have scal : ((k : ℝ)⁻¹) • (diagonal (fun _ => (k : ℝ)) : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hk']
    · simp [hij]
  have hQPr : Qr * Pr = 1 := by
    have := congrArg (fun M => M.map (Int.castRingHom ℝ)) hQP
    simp only [Matrix.map_mul, diagonal_map (map_zero (Int.castRingHom ℝ))] at this
    simp only [Qr, Pr, Matrix.smul_mul, this]
    simpa using scal
  have hPQr : Pr * Qr = 1 := by
    have := congrArg (fun M => M.map (Int.castRingHom ℝ)) hPQ
    simp only [Matrix.map_mul, diagonal_map (map_zero (Int.castRingHom ℝ))] at this
    simp only [Qr, Pr, Matrix.mul_smul, this]
    simpa using scal
  have h1 : Qr.submatrix id h.equiv.symm * Pr.submatrix h.equiv.symm id = 1 := by
    rw [submatrix_mul_equiv _ _ _ h.equiv.symm _, hQPr]; simp
  have h2 : Pr.submatrix h.equiv.symm id * Qr.submatrix id h.equiv.symm = 1 := by
    rw [← submatrix_mul Pr Qr h.equiv.symm id h.equiv.symm Function.bijective_id, hPQr,
      submatrix_one_equiv]
  have := Inertia.inertia_of_congruence' hA _ _ _ (h.transport P d hcert) h1 h2
  simpa using this

omit [Fintype V] in
/-- A connectivity certificate: every vertex other than `r` has a neighbour of smaller depth. -/
theorem connected_of_parent (G : SimpleGraph V) (r : V) (par : V → V) (depth : V → ℕ)
    (h : ∀ v, v ≠ r → G.Adj v (par v) ∧ depth (par v) < depth v) : G.Connected := by
  have reach : ∀ v, G.Reachable v r := by
    intro v
    induction hd : depth v using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      by_cases hv : v = r
      · subst hv; rfl
      · obtain ⟨hadj, hlt⟩ := h v hv
        exact hadj.reachable.trans (ih _ (hd ▸ hlt) _ rfl)
  haveI : Nonempty V := ⟨r⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

end LineGraphCert
