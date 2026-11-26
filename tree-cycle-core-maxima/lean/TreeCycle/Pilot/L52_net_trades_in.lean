import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L52: `net_trades_in`

Group: network. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L52_net_trades_in.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): chains of trades among players of `C` are teams inside `C`, and the trades of a team inside `C` are trades among players of `C`.

**Proof hint.** (1) A player `(k, t k)` of `t`: if `k = s.castSucc` for some edge (`k < n+1`) it is the seller of
`(s, t s.cs, t s.succ) ∈ Ψ ⊆ tradesIn C`; otherwise `k = Fin.last` and it is the buyer of the last
edge's trade. (`Fin.eq_castSucc_or_eq_last` or case on `k.val`). (2) Seller and buyer of
`(s, t s.cs, t s.succ)` are `(s.cs, t s.cs), (s.succ, t s.succ) ∈ pmembers t ⊆ C`.
`simp [tradesIn, teamTrades, pmembers, Trade.seller, Trade.buyer]`. -/
theorem net_trades_in {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (C : Finset (PPlayer n J)) :
    (∀ Ψ : Finset (Trade n J), Ψ ⊆ tradesIn C → ∀ t ∈ teamsOf Ψ, pmembers t ⊆ C) ∧
      ∀ t : PTeam n J, pmembers t ⊆ C → teamTrades t ⊆ tradesIn C := by
  refine ⟨fun Ψ hΨ t ht p hp => ?_, fun t hC x hx => ?_⟩
  · unfold pmembers at hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hp
    have hk2 := k.isLt
    by_cases hk : k = Fin.last (n + 1)
    · obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.succ = k := ⟨⟨n, by omega⟩, Fin.ext (by simp [hk])⟩
      have hmem : (s, t s.castSucc, t s.succ) ∈ tradesIn C := hΨ ((Finset.mem_filter.1 ht).2 s)
      have h3 : (s.succ, t s.succ) ∈ C := (Finset.mem_filter.1 hmem).2.2
      rw [hs] at h3
      exact h3
    · have hk' : k.val ≠ n + 1 := fun h' => hk (Fin.ext (by rw [Fin.val_last]; exact h'))
      obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.castSucc = k := ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩
      have hmem : (s, t s.castSucc, t s.succ) ∈ tradesIn C := hΨ ((Finset.mem_filter.1 ht).2 s)
      have h3 : (s.castSucc, t s.castSucc) ∈ C := (Finset.mem_filter.1 hmem).2.1
      rw [hs] at h3
      exact h3
  · unfold teamTrades at hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (s.castSucc, t s.castSucc) ∈ pmembers t := by
      unfold pmembers
      exact Finset.mem_image.2 ⟨s.castSucc, Finset.mem_univ _, rfl⟩
    have h2 : (s.succ, t s.succ) ∈ pmembers t := by
      unfold pmembers
      exact Finset.mem_image.2 ⟨s.succ, Finset.mem_univ _, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC h1, hC h2⟩

end TriMarket.Pilot
