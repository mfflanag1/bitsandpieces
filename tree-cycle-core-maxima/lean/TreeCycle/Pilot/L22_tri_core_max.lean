import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L17_tri_ub0
import TreeCycle.Pilot.L18_tri_ub12
import TreeCycle.Pilot.L19_tri_attain0
import TreeCycle.Pilot.L20_tri_attain1
import TreeCycle.Pilot.L21_tri_attain2

/-!
# Pilot lemma L22: `tri_core_max`

-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proposition `prop:rho-triangle`, (`eq:ideals`): `H` is the vector of core maxima.

**Proof hint.** `obtain ⟨a, t⟩ := i; fin_cases a`. Sector 0: `tri_attain0` and `tri_ub0`. Sectors 1, 2:
`H q (1, t) = 1 = H q (2, t)` (`rcases t with _ | _ | _ <;> rfl` or `simp [H]`), then
`tri_attain1`/`tri_attain2` and `(tri_ub12 hp t).1`/`.2`. -/
theorem tri_core_max (q : ℕ) (i : Player (Lab q)) : IsCoreMax (Mq q) i (H q i) := by
  obtain ⟨a, t⟩ := i
  have h1 : H q (1, t) = 1 := by rcases t with _ | _ | _ <;> simp [H]
  have h2 : H q (2, t) = 1 := by rcases t with _ | _ | _ <;> simp [H]
  have key0 : IsCoreMax (Mq q) (0, t) (H q (0, t)) := by
    unfold IsCoreMax
    exact ⟨tri_attain0 q t, fun p hp => tri_ub0 hp t⟩
  have key1 : IsCoreMax (Mq q) (1, t) (H q (1, t)) := by
    rw [h1]
    unfold IsCoreMax
    exact ⟨tri_attain1 q t, fun p hp => (tri_ub12 hp t).1⟩
  have key2 : IsCoreMax (Mq q) (2, t) (H q (2, t)) := by
    rw [h2]
    unfold IsCoreMax
    exact ⟨tri_attain2 q t, fun p hp => (tri_ub12 hp t).2⟩
  fin_cases a
  exacts [key0, key1, key2]

end TriMarket.Pilot
