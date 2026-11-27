import TreeCycle.Pilot.DefsTriangle
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Gaps: definitions for `prop:simplex` (no proofs)

`manuscript.tex` l. 521–596. The map `p ↦ (α, l₀, (d_s, r_s, e_s, f_s)_(s ≤ q), h)` from
`core(M_q)` to the solutions of (`eq:simplex`), its inverse (`eq:diagonal-triangle`,
`eq:recursion`; this is the pilot's `alloc`), and the simplex coordinates
`((q+1)α, l₀, (d_s, r_s, e_s, f_s), h)`, which lie in the standard simplex with `4q+3`
vertices (dimension `4q+2`).

The pilot's `Params` eliminates `h = 1 - (q+1)α - l₀ - Σ(d+r+e+f)`; the simplex coordinates
`coordsOf` put it back. `Params` has `ℕ`-indexed families; only indices `k < q` matter, so
parameter vectors are compared with `Params.Agree q`.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The map `p ↦ (α, l₀, d, r, e, f)` of `prop:simplex` (index `k` is the paper's `s = k+1`):
`α = p(a_(L_0))`, `l₀ = p(c_(L_0))`, `d_s = p(b_(O_s))`, `r_s = p(c_(R_s))`,
`e_s = o_s - l_(s-1)`, `f_s = l_s - α - r_s - d_s - o_s` with `o_s = p(c_(O_s))`,
`l_s = p(c_(L_s))`. Indices `k ≥ q` are set to `0`. -/
def toParams (q : ℕ) (p : Player (Lab q) → ℚ) : Params where
  α := p (0, Lab.L 0)
  l0 := p (2, Lab.L 0)
  d k := if h : k < q then p (1, Lab.O ⟨k, h⟩) else 0
  r k := if h : k < q then p (2, Lab.R ⟨k, h⟩) else 0
  e k := if h : k < q then p (2, Lab.O ⟨k, h⟩) - p (2, Lab.L ⟨k, by omega⟩) else 0
  f k := if h : k < q then
      p (2, Lab.L ⟨k + 1, by omega⟩) - p (0, Lab.L 0) - p (2, Lab.R ⟨k, h⟩) -
        p (1, Lab.O ⟨k, h⟩) - p (2, Lab.O ⟨k, h⟩)
    else 0

/-- Two parameter vectors agree on the indices that matter (`k < q`). -/
def _root_.TriMarket.Pilot.Params.Agree (q : ℕ) (π π' : Params) : Prop :=
  π.α = π'.α ∧ π.l0 = π'.l0 ∧
    ∀ k < q, π.d k = π'.d k ∧ π.r k = π'.r k ∧ π.e k = π'.e k ∧ π.f k = π'.f k

/-- Index set of the simplex coordinates `((q+1)α, l₀, (d_s, r_s, e_s, f_s)_(s ≤ q), h)`;
it has `4q+3` elements. -/
abbrev SIdx (q : ℕ) := Unit ⊕ Unit ⊕ (Fin q × Fin 4) ⊕ Unit

/-- Parameters from simplex coordinates: `α = w₀/(q+1)`, `l₀ = w₁`, `(d,r,e,f)_k = w_(k,0..3)`;
the coordinate `h` is not used (it is determined by `Σ w = 1`). -/
def paramsOf (q : ℕ) (w : SIdx q → ℚ) : Params where
  α := w (Sum.inl ()) / ((q : ℚ) + 1)
  l0 := w (Sum.inr (Sum.inl ()))
  d k := if h : k < q then w (Sum.inr (Sum.inr (Sum.inl (⟨k, h⟩, 0)))) else 0
  r k := if h : k < q then w (Sum.inr (Sum.inr (Sum.inl (⟨k, h⟩, 1)))) else 0
  e k := if h : k < q then w (Sum.inr (Sum.inr (Sum.inl (⟨k, h⟩, 2)))) else 0
  f k := if h : k < q then w (Sum.inr (Sum.inr (Sum.inl (⟨k, h⟩, 3)))) else 0

/-- Simplex coordinates of a parameter vector: `((q+1)α, l₀, (d,r,e,f)_k, h)` with
`h = 1 - (q+1)α - l₀ - Σ_(k<q) (d_k + r_k + e_k + f_k)`. -/
def coordsOf (q : ℕ) (π : Params) : SIdx q → ℚ
  | Sum.inl _ => ((q : ℚ) + 1) * π.α
  | Sum.inr (Sum.inl _) => π.l0
  | Sum.inr (Sum.inr (Sum.inl (k, i))) =>
      (![π.d k.val, π.r k.val, π.e k.val, π.f k.val] : Fin 4 → ℚ) i
  | Sum.inr (Sum.inr (Sum.inr _)) =>
      1 - (((q : ℚ) + 1) * π.α + π.l0 + ∑ k ∈ range q, (π.d k + π.r k + π.e k + π.f k))

end TriMarket.Gaps
