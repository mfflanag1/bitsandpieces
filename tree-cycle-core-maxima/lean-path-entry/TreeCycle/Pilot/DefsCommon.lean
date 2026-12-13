import TreeCycle.TriMarket
import TreeCycle.Pilot.DefsNetwork

/-!
# Pilot: shared definitions (no proofs)

Definitions used by the general triangle family `M_q` and the subsidy family `M^ℓ`.
This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Pilot

open Finset TriMarket

/-- The diagonal matching `{(j, j, j) : j ∈ J}`. -/
def diag (J : Type*) [Fintype J] [DecidableEq J] : Finset (Team J) :=
  univ.image fun j => (j, j, j)

/-- The feasible set of (`eq:subsidy`): `y_i ≥ H_i / 3` for every player and
`y(t) ≥ w(t)` for every team. The protected subsidy `s(M)` is the minimum of
`y(N) - T` over this set, with `H` the core maxima of `M`. -/
def SubsidyFeasible {J : Type*} (M : Market J) (H : Player J → ℚ) (y : Player J → ℚ) :
    Prop :=
  (∀ i, H i / 3 ≤ y i) ∧ ∀ t, M.worth t ≤ pay y t

end TriMarket.Pilot

