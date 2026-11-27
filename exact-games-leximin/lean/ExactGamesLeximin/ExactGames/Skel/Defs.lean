import ExactGamesLeximin.ExactGames.Rational

/-!
# Definitions (no proofs)

Paper: `paper/manuscript.tex`.  Reuses the
definitions of `Basic.lean`, `Staged.lean` and `Rational.lean` (`Core`, `slack`, `Tight`,
`IsExact`, `ZeroNormalized`, `Decomposable`, `IsCut`, `ExactPartition`, `theta`, `IsLmin`,
`StagedHyp`, `IntegerValued`, `SlackCutRealized`, `TightSplitRealized`).

**Players are `Fin n`; a family's players are numbered by `i.val`**, with the order fixed in
each family's section below.  Generators are written as functions `ℕ → ℝ` of the player
index, as sums of indicator terms that transcribe the paper's formulas.
-/

namespace ExactGames.Skel

open Finset ExactGames

noncomputable section

variable {n : ℕ}

/-! ## General tools -/

/-- Lemma 3.1's lower envelope `v(S) = min_j G_j(S)` over an arbitrary finite nonempty
index type (duplicated generators are allowed; they do not change `v`). -/
def envOf {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Fin n → ℝ) : Finset (Fin n) → ℝ :=
  fun S => univ.inf' univ_nonempty (fun j => xs (G j) S)

/-- The coalition of the players whose index lies in `K`. -/
def cf (n : ℕ) (K : Finset ℕ) : Finset (Fin n) := univ.filter (fun i => i.val ∈ K)

/-- The tangent cone of the core at `φ` (Section 4): `d(N) = 0` and `d(T) ≥ 0` for every
proper `φ`-tight coalition `T`. -/
def InTangent (v : Finset (Fin n) → ℝ) (φ d : Fin n → ℝ) : Prop :=
  xs d univ = 0 ∧ ∀ T, T ≠ univ → Tight v φ T → 0 ≤ xs d T

/-- Move `ε` from player `j` to player `i`: `φ + ε (e_i - e_j)`. -/
def shift (φ : Fin n → ℝ) (i j : Fin n) (ε : ℝ) : Fin n → ℝ :=
  fun k => φ k + (if k = i then ε else 0) - (if k = j then ε else 0)

/-- The load `∑_k λ_k [i ∈ T_k]` of weights `λ` on coalitions `T_k` at player `i`. -/
def load {ι : Type} [Fintype ι] (T : ι → Finset (Fin n)) (lam : ι → ℝ) (i : Fin n) : ℝ :=
  ∑ k, if i ∈ T k then lam k else 0

/-! ## Section 7: the standing hypotheses at a tight split -/

/-- Section 7's standing assumptions: `v` zero-normalized and exact, `φ = Lmin(v)`,
`(L, {f, g})` a slack cut of `φ`, and `(P ∪ {f}, Q ∪ {g})` a tight split, `P ⊔ Q = L`. -/
structure SplitHyp (v : Finset (Fin n) → ℝ) (φ : Fin n → ℝ) (L P Q : Finset (Fin n))
    (f g : Fin n) : Prop where
  exact : IsExact v
  zero : ZeroNormalized v
  lmin : IsLmin v φ
  fg : f ≠ g
  cut : IsCut φ L {f, g}
  slack : v {f, g} < xs φ {f, g}
  disj : Disjoint P Q
  union : P ∪ Q = L
  tight1 : Tight v φ (insert f P)
  tight2 : Tight v φ (insert g Q)

/-- `⟨ν^T, d⟩` of (`eq:normal`): `d(T ∩ L) - [f ∈ T] d(P) - [g ∈ T] d(Q)`, with `L = P ∪ Q`. -/
def nuPair (P Q : Finset (Fin n)) (f g : Fin n) (T : Finset (Fin n)) (d : Fin n → ℝ) : ℝ :=
  ∑ i ∈ T ∩ (P ∪ Q), d i - (if f ∈ T then ∑ i ∈ P, d i else 0) -
    (if g ∈ T then ∑ i ∈ Q, d i else 0)

/-- `d ∈ 𝒟_L`: `⟨ν^T, d⟩ ≥ 0` for every proper `φ`-tight coalition `T` (only `d` on `L`
matters). -/
def InDL (v : Finset (Fin n) → ℝ) (φ : Fin n → ℝ) (P Q : Finset (Fin n)) (f g : Fin n)
    (d : Fin n → ℝ) : Prop :=
  ∀ T, T ≠ univ → Tight v φ T → 0 ≤ nuPair P Q f g T d

/-- The extension of `d ∈ ℝ^L` by `d_f = -d(P)`, `d_g = -d(Q)` (and `0` elsewhere). -/
def extL (P Q : Finset (Fin n)) (f g : Fin n) (d : Fin n → ℝ) : Fin n → ℝ :=
  fun k => if k = f then -∑ i ∈ P, d i else if k = g then -∑ i ∈ Q, d i
    else if k ∈ P ∪ Q then d k else 0

/-! ## Section 2: Lorenz domination and Theorem 2.2 as a named hypothesis -/

/-- The sum of the `k` largest coordinates of `x` (`theta x` is nondecreasing). -/
def topSum (x : Fin n → ℝ) (k : ℕ) : ℝ := (((theta x).reverse).take k).sum

/-- `y` Lorenz-dominates `x`: equal totals, and for every `k` the sum of the `k` largest
coordinates of `y` is at most that of `x`, with at least one strict inequality. -/
def LorenzDominates (y x : Fin n → ℝ) : Prop :=
  xs y univ = xs x univ ∧ (∀ k, topSum y k ≤ topSum x k) ∧ ∃ k, topSum y k < topSum x k

/-- **Theorem 2.2** (Llerena–Mauri 2017, Theorem 1), Lorenz half, as a hypothesis: in a game
(`v(∅) = 0`), a core allocation with the exact partition property Lorenz-dominates every other
core allocation.  The Dutta–Ray half is not stated (Lemma 2.3 does not use it). -/
def LlerenaMauriLorenz : Prop :=
  ∀ (n : ℕ) (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ), v ∅ = 0 → x ∈ Core v →
    ExactPartition v x → ∀ y ∈ Core v, y ≠ x → LorenzDominates x y

/-- Definition 2.1: `v` is an exact partition game. -/
def IsEPGame (v : Finset (Fin n) → ℝ) : Prop := ∃ x ∈ Core v, ExactPartition v x

/-- `m_min(h)` of (`eq:staircase`). -/
def mmin : ℕ → ℕ
  | 1 => 4
  | 2 => 3
  | 3 => 3
  | _ => 2

/-! ## Proposition 6.1 (`m ≥ 4`), players `0..m-1` = paper `1..m`, player `m` = `r` -/

namespace F1

/-- `g¹ = (m-1)(e₄ + e_r)`. -/
def g1 (m : ℕ) (k : ℕ) : ℝ := (if k = 3 then (m : ℝ) - 1 else 0) + (if k = m then (m : ℝ) - 1 else 0)
/-- `g² = (m-1)(e₃ + e₄)`. -/
def g2 (m : ℕ) (k : ℕ) : ℝ := (if k = 2 then (m : ℝ) - 1 else 0) + (if k = 3 then (m : ℝ) - 1 else 0)
/-- `g³ = e₁ + e₂ + e₃ + (m-4)e₅ + (m-1)e_r` (no `e₅` term when `m = 4`). -/
def g3 (m : ℕ) (k : ℕ) : ℝ :=
  (if k < 3 then 1 else 0) + (if k = 4 ∧ 4 < m then (m : ℝ) - 4 else 0) +
    (if k = m then (m : ℝ) - 1 else 0)
/-- `g⁴ = φ = 1_{1..m} + (m-2)e_r`. -/
def phi (m : ℕ) (k : ℕ) : ℝ := (if k < m then 1 else 0) + (if k = m then (m : ℝ) - 2 else 0)

def gen (m : ℕ) : Fin 4 → ℕ → ℝ := ![g1 m, g2 m, g3 m, phi m]
def G (m : ℕ) : Fin 4 → Fin (m + 1) → ℝ := fun j i => gen m j i.val
def game (m : ℕ) : Finset (Fin (m + 1)) → ℝ := envOf (G m)
def psi (m : ℕ) : Fin (m + 1) → ℝ := fun i => phi m i.val

end F1

/-! ## Proposition 6.2 (`m ≥ 2`, `h ≥ 4`): `p₁ = 0`, `p₂ = 1`, `Q = [2, m)`, `a = m`,
`b = m+1`, `K = [m+2, m+h)`; `P = [0, m)`, `H = [m, m+h)` -/

namespace F2

def P (m : ℕ) : Finset ℕ := range m
def Q (m : ℕ) : Finset ℕ := Ico 2 m
def K (m h : ℕ) : Finset ℕ := Ico (m + 2) (m + h)
def H (m h : ℕ) : Finset ℕ := Ico m (m + h)
/-- `ρ = h - 2`. -/
def rho (h : ℕ) : ℝ := (h : ℝ) - 2
/-- `D = (h-2)(h-3) = ρ(ρ-1)`. -/
def D (h : ℕ) : ℝ := rho h * (rho h - 1)

/-- `u = D e_{p₂} + D 1_Q + 3D(e_a + e_b) + (2ρ-1)(ρ-1) 1_K`. -/
def u (m h : ℕ) (k : ℕ) : ℝ :=
  (if k = 1 then D h else 0) + (if k ∈ Q m then D h else 0) +
    (if k = m ∨ k = m + 1 then 3 * D h else 0) +
    (if k ∈ K m h then (2 * rho h - 1) * (rho h - 1) else 0)
/-- `z = 4D e_{p₁} + D 1_Q + 2(ρ²-1) 1_K`. -/
def z (m h : ℕ) (k : ℕ) : ℝ :=
  (if k = 0 then 4 * D h else 0) + (if k ∈ Q m then D h else 0) +
    (if k ∈ K m h then 2 * (rho h ^ 2 - 1) else 0)
/-- `w^κ = D e_{p₁} + D 1_Q + 3D(e_a + e_b) + ρ(2ρ-1) 1_{K \ {κ}}`. -/
def w (m h : ℕ) (κ : ℕ) (k : ℕ) : ℝ :=
  (if k = 0 then D h else 0) + (if k ∈ Q m then D h else 0) +
    (if k = m ∨ k = m + 1 then 3 * D h else 0) +
    (if k ∈ (K m h).erase κ then rho h * (2 * rho h - 1) else 0)
/-- `φ = D 1_P + 2D 1_H`. -/
def phi (m h : ℕ) (k : ℕ) : ℝ := (if k ∈ P m then D h else 0) + (if k ∈ H m h then 2 * D h else 0)
/-- `q^j = φ + D(e_{p₁} - e_j)`. -/
def q (m h : ℕ) (j : ℕ) (k : ℕ) : ℝ :=
  phi m h k + (if k = 0 then D h else 0) - (if k = j then D h else 0)

/-- Generators: `u, z, φ`, and for each player `j`: `w^j` if `j ∈ K`, `q^j` if `j ∈ Q`, and
`φ` again otherwise (a duplicate). -/
def gen (m h : ℕ) : Fin 3 ⊕ Fin (m + h) → ℕ → ℝ
  | .inl a => ![u m h, z m h, phi m h] a
  | .inr j => if j.val ∈ K m h then w m h j.val else if j.val ∈ Q m then q m h j.val else phi m h
def G (m h : ℕ) : (Fin 3 ⊕ Fin (m + h)) → Fin (m + h) → ℝ := fun j i => gen m h j i.val
def game (m h : ℕ) : Finset (Fin (m + h)) → ℝ := envOf (G m h)
def psi (m h : ℕ) : Fin (m + h) → ℝ := fun i => phi m h i.val
/-- The coalition `{p₁, a, b} ∪ (K \ {κ})` of the proof. -/
def third (m h κ : ℕ) : Finset ℕ := insert 0 (insert m (insert (m + 1) ((K m h).erase κ)))

end F2

/-! ## Proposition 6.3 (`m ≥ 3`, `h ≥ 2`): `p₁ = 0`, `p₂ = 1`, `p₃ = 2`, `Q = [3, m)`,
`H = [m, m+h)`, `r₁ = m`, `r_h = m+h-1` -/

namespace F3

def Q (m : ℕ) : Finset ℕ := Ico 3 m
def H (m h : ℕ) : Finset ℕ := Ico m (m + h)

/-- `𝖺 = 2e_{p₁} + 3e_{p₃} + 1_Q + 5e_{r₁} + 3·1_{H∖{r₁,r_h}}`. -/
def a (m h : ℕ) (k : ℕ) : ℝ :=
  (if k = 0 then 2 else 0) + (if k = 2 then 3 else 0) + (if k ∈ Q m then 1 else 0) +
    (if k = m then 5 else 0) + (if m < k ∧ k < m + h - 1 then 3 else 0)
/-- `𝖻 = 2e_{p₂} + e_{p₃} + 1_Q + 4e_{r₁} + 3·1_{H∖{r₁}}`. -/
def b (m h : ℕ) (k : ℕ) : ℝ :=
  (if k = 1 then 2 else 0) + (if k = 2 then 1 else 0) + (if k ∈ Q m then 1 else 0) +
    (if k = m then 4 else 0) + (if m < k ∧ k < m + h then 3 else 0)
/-- `𝖼 = 1_Q + (3h+4) e_{r_h}`. -/
def c (m h : ℕ) (k : ℕ) : ℝ :=
  (if k ∈ Q m then 1 else 0) + (if k = m + h - 1 then 3 * (h : ℝ) + 4 else 0)
/-- `φ = e_{p₁} + e_{p₂} + 2e_{p₃} + 1_Q + 3·1_H`. -/
def phi (m h : ℕ) (k : ℕ) : ℝ :=
  (if k < 2 then 1 else 0) + (if k = 2 then 2 else 0) + (if k ∈ Q m then 1 else 0) +
    (if k ∈ H m h then 3 else 0)
/-- `q^j = φ + e_{p₁} - e_j`. -/
def q (m h : ℕ) (j : ℕ) (k : ℕ) : ℝ :=
  phi m h k + (if k = 0 then 1 else 0) - (if k = j then 1 else 0)

/-- Generators: `𝖺, 𝖻, 𝖼, φ`, and for each player `j`: `q^j` if `j ∈ Q`, `φ` otherwise. -/
def gen (m h : ℕ) : Fin 4 ⊕ Fin (m + h) → ℕ → ℝ
  | .inl i => ![a m h, b m h, c m h, phi m h] i
  | .inr j => if j.val ∈ Q m then q m h j.val else phi m h
def G (m h : ℕ) : (Fin 4 ⊕ Fin (m + h)) → Fin (m + h) → ℝ := fun j i => gen m h j i.val
def game (m h : ℕ) : Finset (Fin (m + h)) → ℝ := envOf (G m h)
def psi (m h : ℕ) : Fin (m + h) → ℝ := fun i => phi m h i.val

end F3

/-! ## Proposition 7.5 (`p, q ≥ 2`): `x_1..x_p = [0, p)`, `y_1..y_q = [p, p+q)`,
`f = p+q`, `g = p+q+1` -/

namespace FA

/-- `Π = (2, 2, 1^{p-2})` on the `x`-block. -/
def pi (p : ℕ) (k : ℕ) : ℝ := (if k < 2 then 2 else 0) + (if 2 ≤ k ∧ k < p then 1 else 0)
/-- `Σ = (0, 2, 1^{q-2})` on the `y`-block. -/
def sig (p q : ℕ) (k : ℕ) : ℝ :=
  (if k = p + 1 then 2 else 0) + (if p + 1 < k ∧ k < p + q then 1 else 0)
/-- `Σ' = (0, 4, 1^{q-2})` on the `y`-block. -/
def sig' (p q : ℕ) (k : ℕ) : ℝ :=
  (if k = p + 1 then 4 else 0) + (if p + 1 < k ∧ k < p + q then 1 else 0)
/-- `A₀ = (1^p | 1^q | 2, 2) = φ`. -/
def A0 (p q : ℕ) (k : ℕ) : ℝ :=
  (if k < p + q then 1 else 0) + (if k = p + q ∨ k = p + q + 1 then 2 else 0)
/-- `A₁ = (Π | Σ | 0, 2)`. -/
def A1 (p q : ℕ) (k : ℕ) : ℝ := pi p k + sig p q k + (if k = p + q + 1 then 2 else 0)
/-- `A₂ = (Π | Σ' | 0, 0)`. -/
def A2 (p q : ℕ) (k : ℕ) : ℝ := pi p k + sig' p q k
/-- The "other coordinate" of `A₃^i` that receives `2`: `x_2` for `i = 1`, else `x_1`
(the paper leaves the choice open). -/
def oth (i : ℕ) : ℕ := if i = 0 then 1 else 0
/-- `A₃^i`: `A₀` with `x`-block `0` at `x_i`, `2` at `oth i`, `1` elsewhere, and `y`-block `Σ`. -/
def A3 (p q : ℕ) (i : ℕ) (k : ℕ) : ℝ :=
  (if k < p ∧ k ≠ i then (if k = oth i then 2 else 1) else 0) + sig p q k +
    (if k = p + q ∨ k = p + q + 1 then 2 else 0)
/-- `A₄^j = (Π | 0 at y_1 and y_j, 1 elsewhere | 0, 4)` (`j` the index of `y_j`, `j ≥ 2`). -/
def A4 (p q : ℕ) (j : ℕ) (k : ℕ) : ℝ :=
  pi p k + (if p < k ∧ k < p + q ∧ k ≠ j then 1 else 0) + (if k = p + q + 1 then 4 else 0)

/-- Generators: `A₀, A₁, A₂`, and for each player `j`: `A₃^j` if `j` is an `x`, `A₄^j` if `j`
is `y_2, …, y_q`, `A₀` otherwise. -/
def gen (p q : ℕ) : Fin 3 ⊕ Fin (p + q + 2) → ℕ → ℝ
  | .inl i => ![A0 p q, A1 p q, A2 p q] i
  | .inr j => if j.val < p then A3 p q j.val
      else if p + 1 ≤ j.val ∧ j.val < p + q then A4 p q j.val else A0 p q
def G (p q : ℕ) : (Fin 3 ⊕ Fin (p + q + 2)) → Fin (p + q + 2) → ℝ := fun j i => gen p q j i.val
def game (p q : ℕ) : Finset (Fin (p + q + 2)) → ℝ := envOf (G p q)
def psi (p q : ℕ) : Fin (p + q + 2) → ℝ := fun i => A0 p q i.val

end FA

/-! ## Proposition 7.6 (`q ≥ 3`): `a = 0`, `y_1..y_q = [1, q]`, `f = q+1`, `g = q+2` -/

namespace FB

/-- `B₀ = (1 | 1^q | q-1, q-1) = φ`. -/
def B0 (q : ℕ) (k : ℕ) : ℝ :=
  (if k ≤ q then 1 else 0) + (if k = q + 1 ∨ k = q + 2 then (q : ℝ) - 1 else 0)
/-- `B₁ = (0 | q, q-1, 0^{q-2} | q, 0)`. -/
def B1 (q : ℕ) (k : ℕ) : ℝ :=
  (if k = 1 then (q : ℝ) else 0) + (if k = 2 then (q : ℝ) - 1 else 0) +
    (if k = q + 1 then (q : ℝ) else 0)
/-- `B₂ = (q | 0, q-1, 0^{q-2} | 0, q)`. -/
def B2 (q : ℕ) (k : ℕ) : ℝ :=
  (if k = 0 then (q : ℝ) else 0) + (if k = 2 then (q : ℝ) - 1 else 0) +
    (if k = q + 2 then (q : ℝ) else 0)
/-- `B₃ = (1 | 1, 0, 1^{q-2} | q-1, q)`. -/
def B3 (q : ℕ) (k : ℕ) : ℝ :=
  (if k ≤ q ∧ k ≠ 2 then 1 else 0) + (if k = q + 1 then (q : ℝ) - 1 else 0) +
    (if k = q + 2 then (q : ℝ) else 0)

def gen (q : ℕ) : Fin 4 → ℕ → ℝ := ![B0 q, B1 q, B2 q, B3 q]
def G (q : ℕ) : Fin 4 → Fin (q + 3) → ℝ := fun j i => gen q j i.val
def game (q : ℕ) : Finset (Fin (q + 3)) → ℝ := envOf (G q)
def psi (q : ℕ) : Fin (q + 3) → ℝ := fun i => B0 q i.val

end FB

end

end ExactGames.Skel
