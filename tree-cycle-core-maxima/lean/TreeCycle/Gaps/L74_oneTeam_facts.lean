import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L46_gm_worth_le_v
import TreeCycle.Gaps.L73_oneTeam_core

/-!
# Gaps lemma L74: `oneTeam_facts`

Group: oneteam. Difficulty guess: medium. Uses: `gm_worth_le_v` (L46_gm_worth_le_v), `oneTeam_core` (L73_oneTeam_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L74_oneTeam_facts.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(c), the one-team market is admissible on `G` and every core maximum is one (paper l. 974–979).

**Proof hint.** `hne := hadj.ne`. OnGraph: `A u v _ _ ≠ 0` forces `u = u₀ ∧ v = v₀` (`split_ifs`), and nonnegativity. Admissible: `v univ = 1` (from `oneTeam_core`: any core point has total `v univ`; or recompute) and the vertex `Pi.single`/`fun j => if j = i then 1 else 0` is in the core. Core maximum `1`: the vertex at `i` attains it; `p i ≤ ∑ p = 1` (`Finset.single_le_sum`). -/
theorem oneTeam_facts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u₀ v₀ : V} (hadj : G.Adj u₀ v₀) :
    (oneTeam u₀ v₀).OnGraph G ∧ (oneTeam u₀ v₀).Admissible ∧
      ∀ i, IsCoreMaxIn (oneTeam u₀ v₀).core i 1 := by
  have hne : u₀ ≠ v₀ := hadj.ne
  have hmemiff : ∀ p : V × Unit → ℝ, p ∈ (oneTeam u₀ v₀).core ↔
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := oneTeam_core hne
  have hsum1 : ∀ i : V × Unit, ∑ j, (if j = i then (1 : ℝ) else 0) = 1 := fun i => by simp
  have hunit : ∀ i : V × Unit,
      (fun j : V × Unit => if j = i then (1 : ℝ) else 0) ∈ (oneTeam u₀ v₀).core := fun i =>
    (hmemiff _).2 ⟨fun j => by split_ifs <;> norm_num, hsum1 i⟩
  have hgraph : (oneTeam u₀ v₀).OnGraph G := by
    constructor
    · intro u v i j h
      by_cases hc : u = u₀ ∧ v = v₀
      · obtain ⟨rfl, rfl⟩ := hc
        exact hadj
      · exact absurd (by simp [oneTeam, hc] : (oneTeam u₀ v₀).A u v i j = 0) h
    · intro u v i j
      simp only [oneTeam]
      split_ifs <;> norm_num
  have hv1 : (oneTeam u₀ v₀).v univ = 1 := by
    have h := hunit (u₀, ())
    simp only [GMarket.core, coreOf, Set.mem_setOf_eq] at h
    obtain ⟨h1, _⟩ := h
    rw [← h1]
    exact hsum1 _
  refine ⟨hgraph, ⟨by rw [hv1]; norm_num, ⟨_, hunit (u₀, ())⟩⟩, fun i => ⟨⟨_, hunit i, ?_⟩, fun p hp => ?_⟩⟩
  · simp
  · obtain ⟨hnn, hs⟩ := (hmemiff p).1 hp
    exact (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans hs.le

end TriMarket.Gaps
