import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon
import TreeCycle.Pilot.L49_net_u_eq_of_allowed

/-!
# Pilot lemma L50: `net_total_eq`

Group: network. Difficulty guess: easy. Uses: `net_u_eq_of_allowed` (L49_net_u_eq_of_allowed).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L50_net_total_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): if every player is on an allowed set, the total value is the sum of the pair values of the trades (each credited to its buyer).

**Proof hint.** `unfold PathMarket.totalValue`, rewrite each term by `net_u_eq_of_allowed`, then
`Σ_p Σ_(x ∈ Ψ, x.buyer = p) value x = Σ_(x ∈ Ψ) value x` (`Finset.sum_fiberwise` /
`Finset.sum_fiberwise_of_maps_to` with `g = Trade.buyer`; `buys` is `Ψ.filter (·.buyer = p)`). -/
theorem net_total_eq {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) (P : ℚ)
    {Ψ : Finset (Trade n J)} (h : ∀ p, Allowed Ψ p) :
    M.totalValue P Ψ = ∑ x ∈ Ψ, M.value x := by
  unfold PathMarket.totalValue
  rw [Finset.sum_congr rfl (fun p _ => net_u_eq_of_allowed M P (h p))]
  exact Finset.sum_fiberwise Ψ Trade.buyer M.value

end TriMarket.Pilot
