import Mathlib
import ResultsWave3.Akbari.LineGraphCert

/-!
# Small examples named in the paper, with exact line-graph inertia

* Theorem 1.2 (attainment): `C₄`, `C₅`, `C₆` and the triangle with one pendant edge at each
  vertex give `s(L(G)) = 0, 1, 0, 0` for `L ≡ 0, 1, 2, 3 (mod 4)`; the paper states the last
  line graph has inertia `(3, 0, 3)`.
* Section 5: `s(L(K₃,₃)) = 1`.

`C₄` has a degenerate line graph (two zero eigenvalues); it uses the invertible certificate
(`Q P = P Q = k • 1`).
-/

open Matrix LineGraphCert

namespace AkbariExamples

/-! ### `cyc4`: 4 vertices, 4 edges; certificate inertia (1, 2, 1) -/

/-- Edge list of `cyc4`. -/
def cyc4E : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def cyc4Par : Fin 4 → Fin 4 := ![0, 0, 1, 0]
/-- BFS depth of each vertex. -/
def cyc4Depth : Fin 4 → ℕ := ![0, 1, 2, 1]

/-- Congruence certificate `P` for the line graph of `cyc4` (integer columns). -/
def cyc4P : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, -1, 0;
    1, 1, 0, -1;
    0, 0, 1, 0;
    0, 0, 0, 1]

/-- The diagonal of `Pᵀ A P`. -/
def cyc4d : Fin 4 → ℤ := ![2, -2, 0, 0]

/-- `Q` with `Q P = P Q = 2 • 1`, so `P` is invertible. -/
def cyc4Q : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1;
    -1, 1, -1, 1;
    0, 0, 2, 0;
    0, 0, 0, 2]
/-- The scalar `k` with `Q P = P Q = k • 1`. -/
def cyc4k : ℤ := 2

/-! ### `cyc5`: 5 vertices, 5 edges; certificate inertia (3, 0, 2) -/

/-- Edge list of `cyc5`. -/
def cyc5E : Fin 5 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def cyc5Par : Fin 5 → Fin 5 := ![0, 0, 1, 4, 0]
/-- BFS depth of each vertex. -/
def cyc5Depth : Fin 5 → ℕ := ![0, 1, 2, 2, 1]

/-- Congruence certificate `P` for the line graph of `cyc5` (integer columns). -/
def cyc5P : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, -1, 1, 1;
    1, 1, 0, 0, -1;
    0, 0, 1, -1, -1;
    0, 0, 1, 1, 1;
    0, 0, 0, 0, 1]

/-- The diagonal of `Pᵀ A P`. -/
def cyc5d : Fin 5 → ℤ := ![2, -2, 2, -2, 2]

/-! ### `cyc6`: 6 vertices, 6 edges; certificate inertia (3, 0, 3) -/

/-- Edge list of `cyc6`. -/
def cyc6E : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def cyc6Par : Fin 6 → Fin 6 := ![0, 0, 1, 2, 5, 0]
/-- BFS depth of each vertex. -/
def cyc6Depth : Fin 6 → ℕ := ![0, 1, 2, 3, 2, 1]

/-- Congruence certificate `P` for the line graph of `cyc6` (integer columns). -/
def cyc6P : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, -1, 1, 1, -1;
    1, 1, 0, 0, -1, -1;
    0, 0, 1, -1, -1, 1;
    0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 1, 1]

/-- The diagonal of `Pᵀ A P`. -/
def cyc6d : Fin 6 → ℤ := ![2, -2, 2, -2, 4, -4]

/-! ### `net`: 6 vertices, 6 edges; certificate inertia (3, 0, 3) -/

/-- Edge list of `net`. -/
def netE : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def netPar : Fin 6 → Fin 6 := ![0, 0, 0, 0, 1, 2]
/-- BFS depth of each vertex. -/
def netDepth : Fin 6 → ℕ := ![0, 1, 1, 1, 2, 2]

/-- Congruence certificate `P` for the line graph of `net` (integer columns). -/
def netP : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, -1, 0, 0, -1;
    1, 1, -1, -1, 1, 1;
    0, 0, 1, -1, -1, 1;
    0, 0, 0, 1, -1, -1;
    0, 0, 0, 1, 1, -1;
    0, 0, 0, 0, 0, 1]

/-- The diagonal of `Pᵀ A P`. -/
def netd : Fin 6 → ℤ := ![2, -2, -2, -2, 2, 2]

/-! ### `k33`: 6 vertices, 9 edges; certificate inertia (5, 0, 4) -/

/-- Edge list of `k33`. -/
def k33E : Fin 9 → Fin 6 × Fin 6 :=
  ![(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- BFS parent of each vertex (root `0`), a connectivity certificate. -/
def k33Par : Fin 6 → Fin 6 := ![0, 3, 3, 0, 0, 0]
/-- BFS depth of each vertex. -/
def k33Depth : Fin 6 → ℕ := ![0, 2, 2, 1, 1, 1]

/-- Congruence certificate `P` for the line graph of `k33` (integer columns). -/
def k33P : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, -1, -1, 1, -1, 0, -1, 0, -1;
    1, 1, -1, -1, 1, -1, 1, 1, -1;
    0, 0, 1, -1, -1, 1, 1, -1, 1;
    0, 0, 0, 2, 1, -1, -3, -1, -1;
    0, 0, 0, 0, 2, -2, 0, 0, -1;
    0, 0, 0, 0, 0, 1, 0, -1, 1;
    0, 0, 0, 0, -1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The diagonal of `Pᵀ A P`. -/
def k33d : Fin 9 → ℤ := ![2, -2, -2, 2, 4, -4, -4, 4, 4]

/-- The cycle `C₄`. -/
abbrev C4 : SimpleGraph (Fin 4) := ofEdges cyc4E

/-- `cyc4E` lists every edge of `C4` exactly once. -/
theorem cyc4_edgeList : EdgeList C4 cyc4E :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cyc4_card_edgeSet : Fintype.card C4.edgeSet = 4 :=
  cyc4_edgeList.card_edgeSet

theorem cyc4_connected : C4.Connected :=
  connected_of_parent _ 0 cyc4Par cyc4Depth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem cyc4_cert : cyc4Pᵀ * lineAdjZ cyc4E * cyc4P = diagonal cyc4d := by
  decide +kernel

/-- **Inertia of the line graph of `C4`: (1, 2, 1).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem cyc4_line_inertia :
    let hA := C4.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 1 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 2 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 1 := by
  have hQP : cyc4Q * cyc4P = diagonal (fun _ => cyc4k) := by decide +kernel
  have hPQ : cyc4P * cyc4Q = diagonal (fun _ => cyc4k) := by decide +kernel
  have h := cyc4_edgeList.inertia' cyc4P cyc4Q cyc4d cyc4k (by decide) cyc4_cert hQP hPQ
  have c1 : Fintype.card {j // 0 < cyc4d j} = 1 := by decide +kernel
  have c2 : Fintype.card {j // cyc4d j = 0} = 2 := by decide +kernel
  have c3 : Fintype.card {j // cyc4d j < 0} = 1 := by decide +kernel
  rw [c1, c2, c3] at h
  exact h

/-- Signature of the line graph of `C4`: 0. -/
theorem cyc4_line_signature :
    let hA := C4.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 0 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := cyc4_line_inertia
  rw [h1, h3]; norm_num

/-- The cycle `C₅`. -/
abbrev C5 : SimpleGraph (Fin 5) := ofEdges cyc5E

/-- `cyc5E` lists every edge of `C5` exactly once. -/
theorem cyc5_edgeList : EdgeList C5 cyc5E :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cyc5_card_edgeSet : Fintype.card C5.edgeSet = 5 :=
  cyc5_edgeList.card_edgeSet

theorem cyc5_connected : C5.Connected :=
  connected_of_parent _ 0 cyc5Par cyc5Depth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem cyc5_cert : cyc5Pᵀ * lineAdjZ cyc5E * cyc5P = diagonal cyc5d := by
  decide +kernel

/-- **Inertia of the line graph of `C5`: (3, 0, 2).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem cyc5_line_inertia :
    let hA := C5.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 3 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 2 := by
  have h := cyc5_edgeList.inertia cyc5P cyc5d cyc5_cert (by decide +kernel)
  have c1 : Fintype.card {j // 0 < cyc5d j} = 3 := by decide +kernel
  have c3 : Fintype.card {j // cyc5d j < 0} = 2 := by decide +kernel
  rw [c1, c3] at h
  exact h

/-- Signature of the line graph of `C5`: 1. -/
theorem cyc5_line_signature :
    let hA := C5.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 1 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := cyc5_line_inertia
  rw [h1, h3]; norm_num

/-- The cycle `C₆`. -/
abbrev C6 : SimpleGraph (Fin 6) := ofEdges cyc6E

/-- `cyc6E` lists every edge of `C6` exactly once. -/
theorem cyc6_edgeList : EdgeList C6 cyc6E :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cyc6_card_edgeSet : Fintype.card C6.edgeSet = 6 :=
  cyc6_edgeList.card_edgeSet

theorem cyc6_connected : C6.Connected :=
  connected_of_parent _ 0 cyc6Par cyc6Depth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem cyc6_cert : cyc6Pᵀ * lineAdjZ cyc6E * cyc6P = diagonal cyc6d := by
  decide +kernel

/-- **Inertia of the line graph of `C6`: (3, 0, 3).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem cyc6_line_inertia :
    let hA := C6.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 3 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 3 := by
  have h := cyc6_edgeList.inertia cyc6P cyc6d cyc6_cert (by decide +kernel)
  have c1 : Fintype.card {j // 0 < cyc6d j} = 3 := by decide +kernel
  have c3 : Fintype.card {j // cyc6d j < 0} = 3 := by decide +kernel
  rw [c1, c3] at h
  exact h

/-- Signature of the line graph of `C6`: 0. -/
theorem cyc6_line_signature :
    let hA := C6.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 0 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := cyc6_line_inertia
  rw [h1, h3]; norm_num

/-- The triangle `0-1-2` with one pendant edge at each vertex (`0-3`, `1-4`, `2-5`). -/
abbrev Net : SimpleGraph (Fin 6) := ofEdges netE

/-- `netE` lists every edge of `Net` exactly once. -/
theorem net_edgeList : EdgeList Net netE :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem net_card_edgeSet : Fintype.card Net.edgeSet = 6 :=
  net_edgeList.card_edgeSet

theorem net_connected : Net.Connected :=
  connected_of_parent _ 0 netPar netDepth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem net_cert : netPᵀ * lineAdjZ netE * netP = diagonal netd := by
  decide +kernel

/-- **Inertia of the line graph of `Net`: (3, 0, 3).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem net_line_inertia :
    let hA := Net.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 3 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 3 := by
  have h := net_edgeList.inertia netP netd net_cert (by decide +kernel)
  have c1 : Fintype.card {j // 0 < netd j} = 3 := by decide +kernel
  have c3 : Fintype.card {j // netd j < 0} = 3 := by decide +kernel
  rw [c1, c3] at h
  exact h

/-- Signature of the line graph of `Net`: 0. -/
theorem net_line_signature :
    let hA := Net.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 0 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := net_line_inertia
  rw [h1, h3]; norm_num

/-- The complete bipartite graph `K₃,₃` with parts `{0,1,2}` and `{3,4,5}`. -/
abbrev K33 : SimpleGraph (Fin 6) := ofEdges k33E

/-- `k33E` lists every edge of `K33` exactly once. -/
theorem k33_edgeList : EdgeList K33 k33E :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem k33_card_edgeSet : Fintype.card K33.edgeSet = 9 :=
  k33_edgeList.card_edgeSet

theorem k33_connected : K33.Connected :=
  connected_of_parent _ 0 k33Par k33Depth (by decide +kernel)

/-- The integer congruence certificate, checked by kernel evaluation. -/
theorem k33_cert : k33Pᵀ * lineAdjZ k33E * k33P = diagonal k33d := by
  decide +kernel

/-- **Inertia of the line graph of `K33`: (5, 0, 4).** Counts of positive, zero and
negative eigenvalues (with multiplicity) of the real adjacency matrix of Mathlib's
`lineGraph`. -/
theorem k33_line_inertia :
    let hA := K33.lineGraph.isHermitian_adjMatrix ℝ
    Fintype.card {i // 0 < hA.eigenvalues i} = 5 ∧
    Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
    Fintype.card {i // hA.eigenvalues i < 0} = 4 := by
  have h := k33_edgeList.inertia k33P k33d k33_cert (by decide +kernel)
  have c1 : Fintype.card {j // 0 < k33d j} = 5 := by decide +kernel
  have c3 : Fintype.card {j // k33d j < 0} = 4 := by decide +kernel
  rw [c1, c3] at h
  exact h

/-- Signature of the line graph of `K33`: 1. -/
theorem k33_line_signature :
    let hA := K33.lineGraph.isHermitian_adjMatrix ℝ
    (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} = 1 := by
  intro hA
  obtain ⟨h1, -, h3⟩ := k33_line_inertia
  rw [h1, h3]; norm_num

end AkbariExamples
