import TreeCycle.Pilot.DefsCommon

/-!
# Pilot: definitions for the triangle family `M_q`, all `q` (no proofs)

Section 3 of the tree–cycle paper (`tab:entries`, `eq:witnesses`, `eq:simplex`,
`eq:recursion`, `eq:ideals`). Sectors `0, 1, 2` here are sectors `1, 2, 3`
(players `a_t, b_t, c_t`) in the paper.

Labels: `J = {L_0} ∪ {O_s, L_s, R_s : 1 ≤ s ≤ q}`, encoded as
`Lab q = Fin (q+1) ⊕ Fin q ⊕ Fin q`:
* `Lab.L s` (`s : Fin (q+1)`) is `L_s`, `0 ≤ s ≤ q`;
* `Lab.O k` (`k : Fin q`) is `O_(k+1)`;
* `Lab.R k` (`k : Fin q`) is `R_(k+1)`.
So the paper's `L_s` for `s = k+1` is `Lab.L k.succ`, and `L_(s-1)` is `Lab.L k.castSucc`.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Pilot

open Finset TriMarket

/-- Labels of `M_q`. -/
abbrev Lab (q : ℕ) := Fin (q + 1) ⊕ Fin q ⊕ Fin q

/-- `L_s`, `0 ≤ s ≤ q`. -/
@[match_pattern] abbrev Lab.L {q : ℕ} (s : Fin (q + 1)) : Lab q := Sum.inl s
/-- `O_(k+1)`. -/
@[match_pattern] abbrev Lab.O {q : ℕ} (k : Fin q) : Lab q := Sum.inr (Sum.inl k)
/-- `R_(k+1)`. -/
@[match_pattern] abbrev Lab.R {q : ℕ} (k : Fin q) : Lab q := Sum.inr (Sum.inr k)

/-- Weak labels are `L_s` and `R_s`; strong labels are `O_s`. -/
def Lab.IsWeak {q : ℕ} : Lab q → Prop
  | Lab.O _ => False
  | _ => True

/-- `A = A₁₂` of `tab:entries`: `A(O_s,O_s) = A(O_s,R_s) = 2`. -/
def triA {q : ℕ} : Lab q → Lab q → ℚ
  | Lab.O k, Lab.O k' => if k = k' then 2 else 0
  | Lab.O k, Lab.R k' => if k = k' then 2 else 0
  | _, _ => 0

/-- `B = A₁₃` of `tab:entries`: `B(O_s,O_s) = B(O_s,L_s) = 2`. -/
def triB {q : ℕ} : Lab q → Lab q → ℚ
  | Lab.O k, Lab.O k' => if k = k' then 2 else 0
  | Lab.O k, Lab.L s => if s = k.succ then 2 else 0
  | _, _ => 0

/-- `C = A₂₃` of `tab:entries`: `C(L_s,L_s) = C(R_s,R_s) = C(R_s,L_s) = C(L_(s-1),O_s) = 1`. -/
def triC {q : ℕ} : Lab q → Lab q → ℚ
  | Lab.L s, Lab.L s' => if s = s' then 1 else 0
  | Lab.R k, Lab.R k' => if k = k' then 1 else 0
  | Lab.R k, Lab.L s => if s = k.succ then 1 else 0
  | Lab.L s, Lab.O k => if s = k.castSucc then 1 else 0
  | _, _ => 0

/-- The triangle market `M_q` (`tab:entries`). -/
def Mq (q : ℕ) : Market (Lab q) := ⟨triA, triB, triC⟩

/-- `τ = 1 / (3(q+1))`. -/
def tau (q : ℕ) : ℚ := 1 / (3 * ((q : ℚ) + 1))

/-- The allocation `φ` of (`eq:witnesses`), entries `(a_t, b_t, c_t)`; for `O k` the
paper's index is `s = k + 1`. -/
def phi (q : ℕ) : Player (Lab q) → ℚ
  | (a, Lab.L s) =>
      (![tau q, 1 - (3 * (s.val : ℚ) + 2) * tau q, (3 * (s.val : ℚ) + 1) * tau q] :
        Fin 3 → ℚ) a
  | (a, Lab.R _) => (![tau q, 1 - 2 * tau q, tau q] : Fin 3 → ℚ) a
  | (a, Lab.O k) =>
      (![4 - (3 * ((k.val : ℚ) + 1) - 1) * tau q, tau q, (3 * ((k.val : ℚ) + 1) - 2) * tau q] :
        Fin 3 → ℚ) a

/-- The allocation `ψ` of (`eq:witnesses`). -/
def psi (q : ℕ) : Player (Lab q) → ℚ
  | (a, Lab.L _) => (![0, 0, 1] : Fin 3 → ℚ) a
  | (a, Lab.R _) => (![0, 1, 0] : Fin 3 → ℚ) a
  | (a, Lab.O _) => (![3, 0, 1] : Fin 3 → ℚ) a

/-- The core maxima of (`eq:ideals`): `H_(a_t) = 1/(q+1)` for weak `t`, `H_(a_(O_s)) = 4`,
`H_(b_t) = H_(c_t) = 1`. -/
def H (q : ℕ) : Player (Lab q) → ℚ
  | (a, Lab.O _) => (![4, 1, 1] : Fin 3 → ℚ) a
  | (a, _) => (![1 / ((q : ℚ) + 1), 1, 1] : Fin 3 → ℚ) a

/-- Parameters `(α, l₀, (d_s, r_s, e_s, f_s))` of (`eq:simplex`); index `k : ℕ` stands for
the paper's `s = k + 1`, and `h` is eliminated as `h = 1 - (q+1)α - l₀ - Σ(d+r+e+f)`. -/
structure Params where
  α : ℚ
  l0 : ℚ
  d : ℕ → ℚ
  r : ℕ → ℚ
  e : ℕ → ℚ
  f : ℕ → ℚ

/-- `l_s` from the recursion (`eq:recursion`): `l_s = l₀ + Σ_(k<s) (α + d + r + e + f)`. -/
def Params.ell (π : Params) (s : ℕ) : ℚ :=
  π.l0 + ∑ k ∈ range s, (π.α + π.d k + π.r k + π.e k + π.f k)

/-- `o_s = l_(s-1) + e_s` (`eq:recursion`), for the paper's `s = k + 1`. -/
def Params.o (π : Params) (k : ℕ) : ℚ := π.ell k + π.e k

/-- Solutions of (`eq:simplex`): all parameters nonnegative and `h ≥ 0`. -/
def Params.Feasible (q : ℕ) (π : Params) : Prop :=
  0 ≤ π.α ∧ 0 ≤ π.l0 ∧ (∀ k < q, 0 ≤ π.d k ∧ 0 ≤ π.r k ∧ 0 ≤ π.e k ∧ 0 ≤ π.f k) ∧
    ((q : ℚ) + 1) * π.α + π.l0 + ∑ k ∈ range q, (π.d k + π.r k + π.e k + π.f k) ≤ 1

/-- The allocation with parameters `π` (`eq:diagonal-triangle` and `eq:recursion`):
weak players of sector 1 get `α`; `c_(L_s) = l_s`, `c_(R_s) = r_s`, `b_(O_s) = d_s`,
`c_(O_s) = o_s`, and the diagonal teams are tight. -/
def alloc (q : ℕ) (π : Params) : Player (Lab q) → ℚ
  | (a, Lab.L s) => (![π.α, 1 - π.α - π.ell s.val, π.ell s.val] : Fin 3 → ℚ) a
  | (a, Lab.R k) => (![π.α, 1 - π.α - π.r k.val, π.r k.val] : Fin 3 → ℚ) a
  | (a, Lab.O k) => (![4 - π.d k.val - π.o k.val, π.d k.val, π.o k.val] : Fin 3 → ℚ) a

/-- The parameters of `φ` (`eq:witnesses`): `α = l₀ = d_s = r_s = τ`, `e_s = f_s = 0`
(so `h = τ`). -/
def phiParams (q : ℕ) : Params where
  α := tau q
  l0 := tau q
  d := fun _ => tau q
  r := fun _ => tau q
  e := fun _ => 0
  f := fun _ => 0

/-- The parameters of `ψ` (`eq:witnesses`): the vertex `l₀ = 1`. -/
def psiParams : Params where
  α := 0
  l0 := 1
  d := fun _ => 0
  r := fun _ => 0
  e := fun _ => 0
  f := fun _ => 0

/-- The parameters of the `1/(2q+3)`-protected allocation in the proof of
`prop:rho-triangle`: `α = θ/(q+1)`, `l₀ = h = d_s = r_s = θ`, `e_s = f_s = 0`. -/
def pstarParams (q : ℕ) : Params where
  α := 1 / (2 * (q : ℚ) + 3) / ((q : ℚ) + 1)
  l0 := 1 / (2 * (q : ℚ) + 3)
  d := fun _ => 1 / (2 * (q : ℚ) + 3)
  r := fun _ => 1 / (2 * (q : ℚ) + 3)
  e := fun _ => 0
  f := fun _ => 0

/-- The `1/(2q+3)`-protected allocation `p*` of `prop:rho-triangle`. -/
def pstar (q : ℕ) : Player (Lab q) → ℚ := alloc q (pstarParams q)

/-- The players of sectors 2 and 3 and the weak players of sector 1 left unmatched by
`P_q` (`eq:unmatched`): `U_q = {c_(L_0), a_(L_q), b_(L_q)} ∪ {a_(R_s), b_(O_s), c_(R_s)}`.
Given as the sum of `p` over `U_q`. -/
def sumU (q : ℕ) (p : Player (Lab q) → ℚ) : ℚ :=
  p (2, Lab.L 0) + p (0, Lab.L (Fin.last q)) + p (1, Lab.L (Fin.last q)) +
    ∑ k : Fin q, (p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k))

end TriMarket.Pilot

