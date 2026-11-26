import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L56: `net_sum_biUnion`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L56_net_sum_biUnion.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): the trades of a matching have total pair value equal to its worth.

**Proof hint.** `Finset.sum_biUnion`: for distinct `t, t' ∈ Q` the trade sets are disjoint (a common trade would give
`t s.castSucc = t' s.castSucc`, contradicting `hQ`). For one team, `Finset.sum_image` with the
injective map `s ↦ (s, t s.castSucc, t s.succ)` gives `Σ_s A s (t s.cs) (t s.succ) = worth t`
(`PathMarket.value`, `PathMarket.worth`). -/
theorem net_sum_biUnion {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J)
    {Q : Finset (PTeam n J)} (hQ : PIsMatching Q) :
    ∑ x ∈ Q.biUnion teamTrades, M.value x = ∑ t ∈ Q, M.worth t := by
  have hdisj : (↑Q : Set (PTeam n J)).PairwiseDisjoint teamTrades := by
    intro t ht t' ht' hne
    show Disjoint (teamTrades t) (teamTrades t')
    rw [Finset.disjoint_left]
    intro x hx hx'
    unfold teamTrades at hx hx'
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s', _, hs'⟩ := Finset.mem_image.1 hx'
    have e1 : s' = s := congrArg Prod.fst hs'
    have e2 : t' s'.castSucc = t s.castSucc := congrArg (fun y : Trade n J => y.2.1) hs'
    rw [e1] at e2
    exact hQ t ht t' ht' hne s.castSucc e2.symm
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro t _
  unfold teamTrades
  rw [Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    exact congrArg Prod.fst hab

end TriMarket.Pilot
