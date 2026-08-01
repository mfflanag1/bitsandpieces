import Mathlib
import ResultsWave3.Akbari.LineGraphCert

/-!
# The 14-vertex counterexample `G⋆`: exact inertia of its line graph

`G⋆` (found by Paone and, independently, by Francis and Uptain; not a result of the paper) has
14 vertices and 16 edges. We certify that it is connected and that the adjacency matrix of its
line graph has 9 positive, 0 zero and 7 negative eigenvalues, so `s(L(G⋆)) = 2`.

The certificate: an integer matrix `P` with `Pᵀ A P = diagonal d`, `A` the 0/1 adjacency matrix
of the line graph in the edge order `gstarE`; `d` has 9 positive and 7 negative entries. The
matrices were produced by exact rational symmetric elimination (script `make_certificates.py`)
and are checked here by kernel evaluation (`decide +kernel`), not trusted.
-/

open Matrix LineGraphCert

namespace AkbariGStar

/-! ### `gstar`: 14 vertices, 16 edges; certificate inertia (9, 0, 7) -/

/-- Edge list of `gstar`. -/
def gstarE : Fin 16 → Fin 14 × Fin 14 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 8), (8, 4), (9, 10), (10, 11), (11, 12), (12, 13), (13, 9), (0, 4), (1, 9)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def gstarPar : Fin 14 → Fin 14 := ![0, 0, 1, 0, 0, 4, 5, 8, 4, 1, 9, 10, 13, 9]
/-- BFS depth of each vertex. -/
def gstarDepth : Fin 14 → ℕ := ![0, 1, 2, 1, 1, 2, 3, 3, 2, 2, 3, 4, 4, 3]

/-- Congruence certificate `P` for the line graph of `gstar` (integer columns). -/
def gstarP : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 0, -1;
    1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 0, -1;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 1, 1, 0;
    0, 0, 0, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 0, 0;
    0, 0, 0, 0, 4, 4, -4, -4, 2, -1, -1, 1, 1, 0, -1, 0;
    0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4, 4, -2, 1, 1, -1, -1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, 1, 1, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 0, 1, 0;
    0, 0, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 0, -1, 1]

/-- The diagonal of `Pᵀ A P`. -/
def gstard : Fin 16 → ℤ := ![2, -2, 2, 4, -4, 4, -4, 4, 4, -2, 2, -2, 2, 2, -2, -2]

/-- The graph `G⋆`: square `0-1-2-3`, pentagons `4..8` and `9..13`, bridges `0-4` and `1-9`
(two 5-cycles joined by bridges to adjacent vertices of a 4-cycle). -/
abbrev Gstar : SimpleGraph (Fin 14) := ofEdges gstarE

/-- `gstarE` lists every edge of `Gstar` exactly once. -/
theorem gstar_edgeList : EdgeList Gstar gstarE :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem gstar_card_edgeSet : Fintype.card Gstar.edgeSet = 16 :=
  gstar_edgeList.card_edgeSet

theorem gstar_connected : Gstar.Connected :=
  connected_of_parent _ 0 gstarPar gstarDepth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem gstar_cert : gstarPᵀ * lineAdjZ gstarE * gstarP = diagonal gstard := by
  decide +kernel

/-- **Inertia of the line graph of `Gstar`: (9, 0, 7).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem gstar_line_inertia :
    let hA := Gstar.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 9 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 7 := by
  have h := gstar_edgeList.inertia gstarP gstard gstar_cert (by decide +kernel)
  have c1 : Fintype.card {j // 0 < gstard j} = 9 := by decide +kernel
  have c3 : Fintype.card {j // gstard j < 0} = 7 := by decide +kernel
  rw [c1, c3] at h
  exact h

/-- Signature of the line graph of `Gstar`: 2. -/
theorem gstar_line_signature :
    let hA := Gstar.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 2 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := gstar_line_inertia
  rw [h1, h3]; norm_num

/-- `G⋆` has cyclomatic number `m - n + 1 = 3`, and `2 s(L(G⋆)) = 4 = c(G⋆) + 1`. -/
theorem gstar_cyclomatic :
    let hA := Gstar.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card Gstar.edgeSet : ℤ) - Fintype.card (Fin 14) + 1 = 3 ∧
    2 * ((Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0}) =
      ((Fintype.card Gstar.edgeSet : ℤ) - Fintype.card (Fin 14) + 1) + 1 := by
  intro hA
  have h := gstar_line_signature
  simp only at h
  rw [h, gstar_card_edgeSet]; norm_num

/-- **The conjecture `s(L(G)) ≤ 1` fails for the connected 14-vertex graph `G⋆`.** -/
theorem gstar_counterexample :
    Gstar.Connected ∧ Fintype.card (Fin 14) = 14 ∧
    let hA := Gstar.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 2 :=
  ⟨gstar_connected, rfl, gstar_line_signature⟩

end AkbariGStar
