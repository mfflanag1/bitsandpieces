import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon
import TreeCycle.Pilot.L46_net_u_le_best
import TreeCycle.Pilot.L47_net_u_le_best_sub

/-!
# Pilot lemma L48: `net_total_le`

Group: network. Difficulty guess: easy. Uses: `net_u_le_best` (L46_net_u_le_best), `net_u_le_best_sub` (L47_net_u_le_best_sub).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L48_net_total_le.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:network`(b), first sentence: if some player is not on an allowed set, the total value is at most `W - P`.

**Proof hint.** `0 ≤ W` (each `best ≥ 0`, as in `net_u_le_best`) so `0 < P`. With `p₀` the bad player:
`Σ_p u p = u p₀ + Σ_(p ≠ p₀) u p ≤ (best p₀ - P) + Σ_(p ≠ p₀) best p = W - P`
(`Finset.add_sum_erase`, `Finset.sum_le_sum`, `net_u_le_best`, `net_u_le_best_sub`). -/
theorem net_total_le {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) {P : ℚ}
    (hP : M.W < P) (Ψ : Finset (Trade n J)) (h : ∃ p, ¬ Allowed Ψ p) :
    M.totalValue P Ψ ≤ M.W - P := by
  have hbest0 : ∀ q : PPlayer n J, 0 ≤ M.best q := by
    intro q
    unfold PathMarket.best maxOr0
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      exact le_trans (M.nonneg x.1 x.2.1 x.2.2) (Finset.le_sup' M.value hx)
    · exact le_rfl
  have hW0 : 0 ≤ M.W := Finset.sum_nonneg fun q _ => hbest0 q
  have hP0 : 0 < P := lt_of_le_of_lt hW0 hP
  obtain ⟨p₀, hp₀⟩ := h
  have e1 : M.u P p₀ Ψ + ∑ q ∈ univ.erase p₀, M.u P q Ψ = ∑ q, M.u P q Ψ :=
    Finset.add_sum_erase univ (fun q => M.u P q Ψ) (Finset.mem_univ p₀)
  have e2 : M.best p₀ + ∑ q ∈ univ.erase p₀, M.best q = ∑ q, M.best q :=
    Finset.add_sum_erase univ (fun q => M.best q) (Finset.mem_univ p₀)
  have h1 := net_u_le_best_sub M hP0 p₀ Ψ hp₀
  have h2 : ∑ q ∈ univ.erase p₀, M.u P q Ψ ≤ ∑ q ∈ univ.erase p₀, M.best q :=
    Finset.sum_le_sum fun q _ => net_u_le_best M hP0 q Ψ
  unfold PathMarket.totalValue PathMarket.W
  linarith

end TriMarket.Pilot
