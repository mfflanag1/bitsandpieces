import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L16_isLeximinR_min_ge
import TreeCycle.Gaps.L73_oneTeam_core
import TreeCycle.Gaps.L75_oneTeam_rho

/-! # Lemma L76: `oneTeam_leximin` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(c) (paper l. 979): the leximin allocation of the one-team market is uniform.

**Proof hint.** `isLeximinR_min_ge hx` with the uniform vector (`oneTeam_rho`) gives `x i ≥ 1/K` for all `i`; `∑ x = 1` (`oneTeam_core`) `= ∑ 1/K`; if some `x i > 1/K` then `∑ x > 1` (`Finset.sum_lt_sum`). `le_antisymm`. -/
theorem oneTeam_leximin {V : Type*} [Fintype V] [DecidableEq V] {u₀ v₀ : V} (hne : u₀ ≠ v₀) {x : V × Unit → ℝ}
    (hx : IsLeximinR (oneTeam u₀ v₀).core x) : ∀ i, x i = 1 / (Fintype.card V : ℝ) := by
  have hmemiff := oneTeam_core hne
  have hxK : x ∈ (oneTeam u₀ v₀).core := hx.1
  have hmemc := (oneTeam_rho hne).1
  have hge : ∀ i, 1 / (Fintype.card V : ℝ) ≤ x i := fun i =>
    isLeximinR_min_ge hx hmemc (fun _ => le_refl _) i
  have hsumc : ∑ _i : V × Unit, (1 / (Fintype.card V : ℝ)) = 1 := ((hmemiff _).1 hmemc).2
  have hxs : ∑ i, x i = 1 := ((hmemiff x).1 hxK).2
  have hzero : ∑ i, (x i - 1 / (Fintype.card V : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hxs, hsumc, sub_self]
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hge j))).1 hzero i
    (Finset.mem_univ i)
  linarith

end TriMarket.Gaps
