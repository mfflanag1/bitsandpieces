import Mathlib
import PaddingHC
import MonotoneSelector.Selector.Check
import MonotoneSelector.Selector.Vertices

/-!
# Theorems B, C, C* of the five-player selector note: definitions (no proofs)

Paper: `monotone-selector-five-players/note/main.tex`. Games are `Finset (Fin n) → ℝ`;
`Core` and `Exact` are those of `PaddingHC` (Theorem A). Players `Fin 5` are the paper's
players `0, …, 4` (no shift).

* Section 3.1, Definition `def:family`: `BlockFamily`, `P1`, `P2`, `Safe`.
* Section 3.3, Theorems `thm:C`, `thm:Cstar`: `gmin`, `envW` (`W`), `envStar` (`W_{i*}`).
* Section 3.4 / Table `tab:orbits`: `ofMask`, `k23`, `orbitMasks`, `topo`, `certifiedIstar`.
* Section 2 (balancedness) and Section 4: `InLambda` (`Λ`), `vtx` (its 1,291 vertices, data in
  `Vertices.lean`), `BSIneq`, and the two classical facts used but not formalized,
  `BondarevaShapley5` and `VertexReduction`.
* Section 4.1 (the reduction): `tau` (`τ_a`), `famVal` (a point of the cone `K_j`), `CaseOK`.
-/

namespace Selector

open Finset PaddingHC

/-! ## General block families (any number of players, any finite digraph) -/

/-- A game is balanced if its core is nonempty. -/
def Balanced {n : ℕ} (w : Finset (Fin n) → ℝ) : Prop := (Core w).Nonempty

/-- A block family (Definition `def:family`): a game `v k` at each node `k : ι` and, on each
arc `e : E` from `src e` to `tgt e`, a coalition `B e`. The conditions are separate predicates. -/
structure BlockFamily (n : ℕ) (ι E : Type*) where
  v : ι → Finset (Fin n) → ℝ
  src : E → ι
  tgt : E → ι
  B : E → Finset (Fin n)

namespace BlockFamily

variable {n : ℕ} {ι E : Type*} (F : BlockFamily n ι E)

/-- (P1): `v^s(U) ≤ v^t(U)` for every `U ⊇ B_e`. -/
def P1 : Prop := ∀ e U, F.B e ⊆ U → F.v (F.src e) U ≤ F.v (F.tgt e) U

/-- (P2): `v^s(U) = v^t(U)` for every `U ⊉ B_e`. -/
def P2 : Prop := ∀ e U, ¬ F.B e ⊆ U → F.v (F.src e) U = F.v (F.tgt e) U

/-- Safe: core points `x^k ∈ C(v^k)` with `x^t_i ≥ x^s_i` for every arc `e = (s → t)` and
`i ∈ B_e`. -/
def Safe : Prop :=
  ∃ x : ι → Fin n → ℝ, (∀ k, x k ∈ Core (F.v k)) ∧ ∀ e, ∀ i ∈ F.B e, x (F.src e) i ≤ x (F.tgt e) i

/-- Grand worth `G_k = v^k(N)`. -/
def G (k : ι) : ℝ := F.v k univ

variable [Fintype ι] [Nonempty ι]

/-- `g = min_k G_k`. -/
noncomputable def gmin : ℝ := univ.inf' univ_nonempty F.G

/-- The envelope game `W` of Theorem `thm:C`: `W(S) = max_k v^k(S)` for `∅ ≠ S ≠ N`,
`W(N) = g`, and `W(∅) = 0` (a TU game). -/
noncomputable def envW (S : Finset (Fin n)) : ℝ :=
  if S = univ then F.gmin else if S = ∅ then 0 else univ.sup' univ_nonempty (fun k => F.v k S)

/-- The shifted envelope `W_{i*}` of Theorem `thm:Cstar`:
`W_{i*}(S) = max_k [v^k(S) - (G_k - g) 1(i* ∈ S)]` for `∅ ≠ S ≠ N`, `W_{i*}(N) = g`,
`W_{i*}(∅) = 0`. -/
noncomputable def envStar (istar : Fin n) (S : Finset (Fin n)) : ℝ :=
  if S = univ then F.gmin else if S = ∅ then 0 else
    univ.sup' univ_nonempty (fun k => F.v k S - (F.G k - F.gmin) * (if istar ∈ S then 1 else 0))

end BlockFamily

/-! ## The `K_{2,3}` pattern on five players -/

/-- The coalition with bit mask `m` (`p ∈ S` iff bit `p` of `m` is set). -/
def ofMask (m : ℕ) : Finset (Fin 5) := univ.filter (fun p => Nat.testBit m p.val)

/-- Source `r_j` is game `j`. -/
def r (j : Fin 2) : Fin 5 := ⟨j.val, by omega⟩

/-- Sink `q_k` is game `2 + k`. -/
def q (k : Fin 3) : Fin 5 := ⟨2 + k.val, by omega⟩

/-- The `K_{2,3}` block family with games `v 0, …, v 4` = `r_0, r_1, q_0, q_1, q_2` and arcs
`(j, k) : r_j → q_k` with blocks `Bl j k`. -/
def k23 (v : Fin 5 → Finset (Fin 5) → ℝ) (Bl : Fin 2 → Fin 3 → Finset (Fin 5)) :
    BlockFamily 5 (Fin 5) (Fin 2 × Fin 3) where
  v := v
  src e := r e.1
  tgt e := q e.2
  B e := Bl e.1 e.2

/-- The topology given by six masks `[B00, B01, B02, B10, B11, B12]`. -/
def topoOf (Bm : List ℕ) : Fin 2 → Fin 3 → Finset (Fin 5) := fun j k => ofMask (blk Bm j k)

/-- Table `tab:orbits`, column "masks": the twenty sharp `K_{2,3}` representatives
(repository order). -/
def orbitMasks : List (List ℕ) :=
  [[1, 7, 11, 7, 2, 19], [1, 7, 11, 7, 19, 2], [1, 7, 11, 7, 22, 2], [1, 7, 11, 19, 2, 26],
   [1, 7, 11, 23, 17, 18], [1, 7, 11, 23, 18, 6], [1, 7, 11, 23, 18, 17], [1, 7, 11, 23, 20, 5],
   [1, 7, 11, 23, 20, 6], [1, 7, 11, 23, 20, 17], [1, 7, 11, 23, 20, 18], [1, 7, 11, 29, 9, 12],
   [1, 7, 11, 29, 9, 24], [1, 7, 11, 29, 12, 24], [1, 7, 11, 29, 17, 24], [1, 7, 11, 29, 20, 24],
   [3, 5, 15, 5, 23, 6], [3, 5, 15, 5, 29, 12], [3, 5, 15, 6, 23, 5], [3, 5, 15, 9, 29, 12]]

/-- The topology of orbit `t`. -/
def topo (t : Fin 20) : Fin 2 → Fin 3 → Finset (Fin 5) := topoOf (orbitMasks.getD t [])

/-- Table `tab:orbits`, column "certified `i*`". -/
def certifiedIstar : List (List (Fin 5)) :=
  [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1, 2], [0, 1], [0, 1, 2], [0, 1, 2], [0, 1],
   [0, 1], [0, 2, 3], [0, 3], [0, 3], [0], [0], [0, 1, 2], [0, 2], [0, 1, 2], [0, 3]]

/-! ## Balanced weights (Section 2) -/

/-- `λ ∈ Λ`: nonnegative weights on the proper nonempty coalitions with `Σ_S λ_S 1_S = 1_N`. -/
def InLambda (lam : Finset (Fin 5) → ℝ) : Prop :=
  (∀ S, 0 ≤ lam S) ∧ lam ∅ = 0 ∧ lam univ = 0 ∧ ∀ i, ∑ S ∈ univ.filter (fun S => i ∈ S), lam S = 1

/-- The Bondareva–Shapley inequality of `W` at `λ`: `Σ_S λ_S W(S) ≤ W(N)`. -/
def BSIneq (W : Finset (Fin 5) → ℝ) (lam : Finset (Fin 5) → ℝ) : Prop :=
  ∑ S, lam S * W S ≤ W univ

/-- The weight function of a vertex entry list `(S, num, den)`: `λ(S) = Σ num/den` over the
entries with coalition `S`. -/
noncomputable def lamOf (l : List (ℕ × ℕ × ℕ)) (S : Finset (Fin 5)) : ℝ :=
  ((l.filter (fun e => decide (ofMask e.1 = S))).map (fun e => (e.2.1 : ℝ) / e.2.2)).sum

/-- The `t`-th of the 1,291 listed vertices of `Λ`. -/
noncomputable def vtx (t : Fin 1291) : Finset (Fin 5) → ℝ := lamOf (vertexData.getD t [])

/-- The Bondareva–Shapley theorem for five players (Bondareva 1963, Shapley 1967; cited in the
paper, NOT formalized here): a TU game satisfying every balancedness inequality is balanced. -/
def BondarevaShapley5 : Prop :=
  ∀ W : Finset (Fin 5) → ℝ, W ∅ = 0 → (∀ lam, InLambda lam → BSIneq W lam) → Balanced W

/-- "It suffices to check the vertices of `Λ`", with the vertex list `vtx` (the paper's
1,291-vertex enumeration, re-derived by the strict verifier; NOT formalized here). -/
def VertexReduction : Prop :=
  ∀ W : Finset (Fin 5) → ℝ, (∀ t, BSIneq W (vtx t)) → ∀ lam, InLambda lam → BSIneq W lam

/-- Condition `(c*_{i*})` in vertex form for every family of five exact games satisfying (P1)
and (P2) on the topology `Bl`: `W_{i*}` satisfies the balancedness inequality at every listed
vertex of `Λ`. -/
def CStarVertices (Bl : Fin 2 → Fin 3 → Finset (Fin 5)) (istar : Fin 5) : Prop :=
  ∀ v : Fin 5 → Finset (Fin 5) → ℝ, (∀ a, Exact (v a)) → (k23 v Bl).P1 → (k23 v Bl).P2 →
    ∀ t : Fin 1291, BSIneq ((k23 v Bl).envStar istar) (vtx t)

/-! ## The reduction of Section 4.1 -/

/-- `ℕ → Fin 5`, reducing mod 5. -/
def fin5 (a : ℕ) : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by norm_num)⟩

/-- `τ_a(S) = v^a(S) - (G_a - g) 1(i* ∈ S)` with `g = G_{r_j}`. -/
def tau (v : Fin 5 → Finset (Fin 5) → ℝ) (istar : Fin 5) (j : Fin 2) (a : Fin 5)
    (S : Finset (Fin 5)) : ℝ :=
  v a S - (v a univ - v (r j) univ) * (if istar ∈ S then 1 else 0)

/-- The point of the cone `K_j` given by the games `v` and witness points `x a S`
(`S` a mask), read through the variable keys of `Check.lean`: key `xkey a S p ↦ x a S p`,
key `vkey a U ↦ v a (ofMask U)`. -/
noncomputable def famVal (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ)
    (k : ℕ) : ℝ :=
  if k < 800 then x (fin5 (k / 5 / 32)) (k / 5 % 32) (fin5 (k % 5))
  else v (fin5 ((k - 800) / 32)) (ofMask ((k - 800) % 32))

/-- Value of a sparse form at a point. -/
def evalF (val : ℕ → ℝ) (f : Form) : ℝ := (f.map (fun e => (e.2 : ℝ) * val e.1)).sum

/-- `(v, x)` is a point of the cone `K_j` for the topology `Bm`: (P1), (P2) on every arc,
`G_{r_j} ≤ G_{r_{1-j}}`, and each `x a S` is a core point of `v a` tight at `ofMask S`. -/
def ConePoint (Bm : List ℕ) (j : Fin 2) (v : Fin 5 → Finset (Fin 5) → ℝ)
    (x : Fin 5 → ℕ → Fin 5 → ℝ) : Prop :=
  (k23 v (topoOf Bm)).P1 ∧ (k23 v (topoOf Bm)).P2 ∧ v (r j) univ ≤ v (r j.rev) univ ∧
    ∀ a S, x a S ∈ Core (v a) ∧ ∑ p ∈ ofMask S, x a S p = v a (ofMask S)

/-- The shifted point `y + c e_{i*}` of the proofs of Theorems `thm:C` and `thm:Cstar`. -/
def shiftPt {n : ℕ} (y : Fin n → ℝ) (istar : Fin n) (c : ℝ) : Fin n → ℝ :=
  fun i => y i + if i = istar then c else 0

/-- The case `(j, λ)` of the reduction: for every family of exact games satisfying (P1), (P2)
on `topoOf Bm` with `G_{r_j} ≤ G_{r_{1-j}}`, and every choice `a(S)` of a game per coalition,
`Σ_S λ_S τ_{a(S)}(S) ≤ g` (i.e. `ε_{λ,a} ≤ 0`), where `λ = lamOf l`. -/
def CaseOK (Bm : List ℕ) (istar : Fin 5) (j : Fin 2) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ v : Fin 5 → Finset (Fin 5) → ℝ, (∀ a, Exact (v a)) → (k23 v (topoOf Bm)).P1 →
    (k23 v (topoOf Bm)).P2 → v (r j) univ ≤ v (r j.rev) univ →
    ∀ ch : Finset (Fin 5) → Fin 5, ∑ S, lamOf l S * tau v istar j (ch S) S ≤ v (r j) univ

end Selector
