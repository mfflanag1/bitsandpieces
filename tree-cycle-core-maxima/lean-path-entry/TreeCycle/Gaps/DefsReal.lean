import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.DefsSubsidy

/-!
# Gaps: real-valued cores, core maxima and leximin (no proofs)

Gap 1 of `PILOT/STATEMENT_REVIEW.md` (everything in the pilot is over `ℚ`) and gap 2
(existence of the leximin allocation). The paper works in `ℝ^N`
(`manuscript.tex` l. 276–280, 300–323).

* `coreOf v` is the core `{p ∈ ℝ^N : p(N) = v(N), p(S) ≥ v(S) ∀ S}` of a real TU game.
* `IsCoreMaxIn K i h`, `ProtectedR`, `IsLeximinR` are the real copies of the pilot's
  `IsCoreMax`, `Protected`, `LexCore.IsLeximin` (same shape, `ℚ` replaced by `ℝ`).
* For the triangle markets of the pilot (rational, in fact integer, pair values) the real
  coalition function `Market.vR` is the maximum over matchings of the worths, computed in `ℝ`;
  `Market.coreR` is its real core. The data `A, B, C` stay the pilot's `ℚ` matrices: the
  markets `M_q`, `M^ℓ` of the paper have integer entries, so nothing is lost.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Gaps

open Finset TriMarket

section Generic

variable {ι : Type*} [Fintype ι]

/-- The core of a real TU game `v`: efficient allocations with `p(S) ≥ v(S)` for every `S`. -/
def coreOf (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {p | ∑ i, p i = v univ ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, p i}

/-- `h` is the maximum of coordinate `i` over `K` (the core maximum `H_i` when `K` is a core). -/
def IsCoreMaxIn (K : Set (ι → ℝ)) (i : ι) (h : ℝ) : Prop :=
  (∃ p ∈ K, p i = h) ∧ ∀ p ∈ K, p i ≤ h

/-- `θ`-protection: `p_i ≥ θ H_i` for every player. -/
def ProtectedR (H : ι → ℝ) (θ : ℝ) (p : ι → ℝ) : Prop := ∀ i, θ * H i ≤ p i

/-- Strict lexicographic order on `Fin n → ℝ`. -/
def LexLtR {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  ∃ k : Fin n, (∀ j, j < k → a j = b j) ∧ a k < b k

/-- Nondecreasing rearrangement. -/
noncomputable def upR {n : ℕ} (f : Fin n → ℝ) : Fin n → ℝ := f ∘ Tuple.sort f

/-- Nondecreasing rearrangement of `y : ι → ℝ` with respect to an enumeration `e`. -/
noncomputable def sortedUpR {n : ℕ} (e : ι ≃ Fin n) (y : ι → ℝ) : Fin n → ℝ := upR (y ∘ e.symm)

/-- `x` is the leximin point of `K`: `x ∈ K` and every other point of `K` has a strictly
lexicographically smaller nondecreasing rearrangement (for every enumeration). Same shape as
`LexCore.IsLeximin`; uniqueness is built in. -/
def IsLeximinR (K : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, y ≠ x → ∀ e : ι ≃ Fin (Fintype.card ι),
    LexLtR (sortedUpR e y) (sortedUpR e x)

end Generic

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Payoff of a team under a real vector. -/
def payR (p : Player J → ℝ) (t : Team J) : ℝ := p (0, t.1) + p (1, t.2.1) + p (2, t.2.2)

/-- The feasible set of (`eq:subsidy`) over `ℝ`: `y_i ≥ H_i/3` and `y(t) ≥ w(t)`. -/
def SubsidyFeasibleR (M : Market J) (H : Player J → ℝ) (y : Player J → ℝ) : Prop :=
  (∀ i, H i / 3 ≤ y i) ∧ ∀ t, (M.worth t : ℝ) ≤ payR y t

/-- The sum of `p` over the unmatched set `U_q` of (`eq:unmatched`), real version of
`TriMarket.Pilot.sumU`. -/
def sumUR (q : ℕ) (p : Player (Pilot.Lab q) → ℝ) : ℝ :=
  p (2, Pilot.Lab.L 0) + p (0, Pilot.Lab.L (Fin.last q)) + p (1, Pilot.Lab.L (Fin.last q)) +
    ∑ k : Fin q, (p (0, Pilot.Lab.R k) + p (1, Pilot.Lab.O k) + p (2, Pilot.Lab.R k))

/-- Cast of a rational vector. -/
def castR {ι : Type*} (p : ι → ℚ) : ι → ℝ := fun i => (p i : ℝ)

end TriMarket.Gaps

namespace TriMarket.Market

open Finset TriMarket

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The real coalition function: the largest worth (computed in `ℝ`) of a matching inside `S`. -/
noncomputable def vR (M : Market J) (S : Finset (Player J)) : ℝ :=
  (matchingsIn S).sup' ⟨∅, empty_mem_matchingsIn S⟩ fun P => ∑ t ∈ P, (M.worth t : ℝ)

/-- The real core `{p ∈ ℝ^N : p(N) = T, p(S) ≥ v(S)}` of a triangle market. -/
def coreR (M : Market J) : Set (Player J → ℝ) := Gaps.coreOf M.vR

end TriMarket.Market

