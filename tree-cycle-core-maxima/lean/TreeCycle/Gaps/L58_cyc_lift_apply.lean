import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L58: `cyc_lift_apply` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Values of the lift at the players of the cycle sectors and of the zero sectors.

**Proof hint.** `cycLift`: for `u = c k`, `Finset.sum_eq_single k` (other indices `k'` have `c k ≠ c k'` by `hc`); for `u` off the cycle every summand is `0` (`Finset.sum_eq_zero`). -/
theorem cyc_lift_apply {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c)
    (z : Player (Lab q) → ℝ) :
    (∀ k j, cycLift q n c z (c k, j) = if h : k.val < 3 then z (⟨k.val, h⟩, j) else Dcol j) ∧
      ∀ u, (∀ k, u ≠ c k) → ∀ j, cycLift q n c z (u, j) = 0 := by
  constructor
  · intro k j
    simp only [cycLift]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (hc h).symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u hu j
    simp only [cycLift]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (hu k)]

end TriMarket.Gaps
