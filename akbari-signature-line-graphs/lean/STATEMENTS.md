# Lean statements: signature of line graphs

Lean 4.32.1 with Mathlib (`v4.32.1`, commit pinned in `lake-manifest.json`). Build from this
directory with `lake build`. To print the axioms, run `lake env lean AxiomsAkbari.lean`. The
output is saved in `axioms_output.txt`.

**Status.**
- Every theorem below is machine-checked.
- There is no `sorry`, no `admit`, no `native_decide` and no new axiom.
- `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`, or a subset of them.

**What the paper claims, and what is certified here.**
- **Theorem 1.1** (minimum order 14) has two parts:
  - **Orders 13 and below** (no counterexample) is Proposition 3.1. It is an exhaustive computation
    over about 2.3 × 10^10 graphs and is **not** in Lean.
  - **Order 14** is attained by the graph `G⋆` of Paone and of Francis–Uptain. This half is
    certified here: `G⋆` is connected, has 14 vertices and 16 edges, and its line graph has
    inertia (9, 0, 7), so `s(L(G⋆)) = 2`.
- **Section 4.** Of the lemmas the paper proves by hand, Lemmas 4.1–4.3 are formalized.
- **Attainment examples.** The examples for Theorem 1.2 and the `K₃,₃` example of Section 5 are
  certified.

**How the inertia is certified.**
- Eigenvalues are Mathlib's `Matrix.IsHermitian.eigenvalues` of the real adjacency matrix
  `SimpleGraph.adjMatrix ℝ` of Mathlib's `SimpleGraph.lineGraph`. They come from the spectral
  theorem and are counted with multiplicity.
- `Inertia.lean` proves the half of Sylvester's law of inertia that is needed: from any real
  `P` with `Pᵀ A P = diagonal d`, the positive and negative entries of `d` are lower bounds for
  the positive and negative eigenvalue counts.
- The integer matrices `P`, `d` (and `Q`, `k` for `C₄`) were produced by
  `make_certificates.py`, using exact rational elimination. Lean does **not** trust them: each
  identity `Pᵀ A P = diagonal d` (and `Q P = P Q = k·I`) is re-checked by kernel evaluation with
  `decide +kernel`. That tactic is plain kernel reduction with no extra axiom; it is not
  `native_decide`.
- The 0/1 matrix `A` is itself derived inside Lean from the edge list. It is proved equal to
  Mathlib's line-graph adjacency matrix under an explicit bijection between list positions and
  edges.

## `ResultsWave3/Akbari/Inertia.lean`: general linear algebra

| Lean name | Mathematical content |
|---|---|
| `Inertia.quad_eigen` | `xᵀ A x = Σ λᵢ yᵢ²` with `y = Uᵀ x` (spectral theorem). |
| `Inertia.card_pos_le`, `card_neg_le` | Suppose `Pᵀ A P = diagonal d` for some real `P`, with no invertibility assumed. Then `#{j : dⱼ > 0} ≤ n₊(A)` and `#{j : dⱼ < 0} ≤ n₋(A)`. |
| `Inertia.inertia_of_congruence` | If `d` also has no zero entry and as many entries as `A` has rows, then `(n₊, n₀, n₋)(A) = (#{d>0}, 0, #{d<0})`. |
| `Inertia.inertia_of_congruence'` | With `Q P = 1` and `P Q = 1`, the same holds with zero entries allowed: `n₀(A) = #{d = 0}`. |

## `ResultsWave3/Akbari/LineGraphCert.lean`: from edge lists to Mathlib's line graph

| Lean name | Mathematical content |
|---|---|
| `LineGraphCert.ofEdges E` | The simple graph with edge list `E : Fin m → V × V`. |
| `LineGraphCert.lineAdjZ E` | The 0/1 matrix in which two distinct listed edges are adjacent iff they share an endpoint. |
| `LineGraphCert.EdgeList G E` | `E` lists every edge of `G` exactly once. Three finite facts, checked by `decide`. |
| `EdgeList.equiv`, `EdgeList.adjMatrix_submatrix` | The bijection `Fin m ≃ G.edgeSet`. Under it, `adjMatrix ℝ (lineGraph G)` equals `lineAdjZ E`. |
| `EdgeList.inertia` / `EdgeList.inertia'` | An integer certificate for `lineAdjZ E` (nondegenerate / invertible) determines the eigenvalue sign counts of `adjMatrix ℝ (lineGraph G)`. |
| `LineGraphCert.connected_of_parent` | Connectivity from a BFS parent and depth certificate. |

## `ResultsWave3/Akbari/GStar.lean`: the counterexample `G⋆`

`G⋆` has the square `0-1-2-3`, the pentagons `4..8` and `9..13`, and the bridges `0-4` and `1-9`.
These are two 5-cycles joined by bridges to adjacent vertices of a 4-cycle, as described in the
paper and in the supplement's `witness_check.py`.

| Lean name | Mathematical content |
|---|---|
| `gstar_edgeList`, `gstar_card_edgeSet` | The edge list is exact, and `G⋆` has 16 edges (on `Fin 14`, so 14 vertices). |
| `gstar_connected` | `G⋆` is connected. |
| `gstar_cert` | `Pᵀ A P = diag(2,-2,2,4,-4,4,-4,4,4,-2,2,-2,2,2,-2,-2)` with integer `P` (entries at most 4 in absolute value). |
| `gstar_line_inertia` | **`In(L(G⋆)) = (9, 0, 7)`.** |
| `gstar_line_signature` | `s(L(G⋆)) = 2`. |
| `gstar_cyclomatic` | `c(G⋆) = 3` and `2 s(L(G⋆)) = c(G⋆) + 1`: equality in the Paone–Paone bound. |
| `gstar_counterexample` | A connected 14-vertex graph with `s(L(G)) = 2`, which refutes `s(L(G)) ≤ 1`. |

The isomorphism of this `G⋆` with Paone's graph6 string is not checked in Lean. The supplement's
`witness_check.py` checks it.

## `ResultsWave3/Akbari/Examples.lean`: examples named in the paper

| Lean name | Graph | Inertia of the line graph | Signature | Paper |
|---|---|---|---|---|
| `cyc4_line_inertia` | `C₄` | (1, 2, 1), with an invertible certificate | 0 | Theorem 1.2 attained, `L ≡ 0` |
| `cyc5_line_inertia` | `C₅` | (3, 0, 2) | 1 | Theorem 1.2 attained, `L ≡ 1` |
| `cyc6_line_inertia` | `C₆` | (3, 0, 3) | 0 | Theorem 1.2 attained, `L ≡ 2` |
| `net_line_inertia` | triangle with one pendant edge at each vertex | (3, 0, 3) | 0 | Theorem 1.2 attained, `L ≡ 3` ("inertia (3,0,3)") |
| `k33_line_inertia` | `K₃,₃` | (5, 0, 4) | 1 | Section 5: `s(L(K₃,₃)) = 1` |

Each example also has `*_edgeList`, `*_connected`, `*_cert` and `*_line_signature`.

## `ResultsWave3/Akbari/Pivots.lean`: Lemmas 4.1–4.3

A pendant tree is a rooted tree, represented as `RTree.node (children : List RTree)`. The pivot
is defined by the paper's equation (6):

    piv (node cs) = (#cs − 1) − Σ_{c ∈ cs} 1 / piv c

For a vertex with `j` children this is `d(v) − 2 − Σ 1/a(c)`, since `d(v) = j + 1`.

| Lean name | Mathematical content |
|---|---|
| `piv_oddQuot`, `piv_ne_zero` | **Lemma 4.1** (Paone and Paone): every pivot is a quotient of two odd integers, so it is nonzero. |
| `sigma` | `σ` of equation (9). |
| `negCount`, `posCount` | `N_v` and `P_v`: the numbers of vertices of the subtree with negative and with positive pivot. |
| `claim_i`, `claim_ii` | Claims (i) and (ii) in the proof of Lemma 4.2. |
| `branch` | **Lemma 4.2**: `N_v − P_v ≥ σ(a(v))`. |
| `alpha`, `dContrib` | `αᵢ = kᵢ − Σ 1/a(c)` (equation (7)) and `dᵢ = Σ (P_c − N_c)` for a cycle vertex. |
| `trees_vertex`, `trees` | **Lemma 4.3**: `dᵢ ≤ 0`, `dᵢ ≤ −1` whenever `αᵢ > 0`, and hence `D₊ ≤ −d_T`. |

These are statements about the recursively defined numbers, which is how the paper states the
lemmas. One step is **not** formalized: that these numbers are the pivots of the symmetric
elimination of `Q(G) − 2I`, together with the identity (8), `s(L(G)) = d_T + s(N)`.

## Not formalized, and why

- **Proposition 3.1 / Theorem 1.1 below order 14.** Exhaustive enumeration of about
  2.3 × 10^10 graphs is far outside what Lean can check. The Lean work certifies only the order-14
  witness.
- **Lemma 2.1** (`In(L(G))` via `Q(G) − 2I`) and **Corollary 2.2.** These are classical
  `BBᵀ`/`BᵀB` facts. They are not needed for `G⋆`, whose line-graph inertia is certified
  directly.
- **Proposition 2.4.** It rests on Guo's theorem on Laplacian eigenvalues of trees, which is not
  in Mathlib.
- **Lemma 4.4 and the proof of Theorem 1.2.** These need eigenvalue monotonicity along
  `N(t)`, root multiplicities and Descartes' rule of signs, together with identity (8).
- **Remark 4.5** (the exhaustive unicyclic check). This is a computation and is not in Lean.
