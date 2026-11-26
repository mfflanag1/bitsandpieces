import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L49: `net_u_eq_of_allowed`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L49_net_u_eq_of_allowed.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): on allowed sets the values are `0`, `w_x`, `w_x` (the penalised valuation is the pair value of the unique purchase, if any).

**Proof hint.** Sector 1: no trade has buyer in sector 0 (`x.1.succ ≠ 0`, `Fin.succ_ne_zero`), so `buys Ψ p = ∅`;
`|S| ≤ 1` gives `max(|S|-1,0) = 0`. Sector K: `|B| ≤ 1`: `B = ∅` (both 0) or `B = {x}`
(`Finset.card_eq_one`): `-P + (P + w x) = w x`; `maxOr0 {x} f = f x` (`Finset.sup'_singleton`).
Interior: `(0,0)` gives 0 = 0; `(1,1)` gives `-2P + (2P + w x) = w x`. -/
theorem net_u_eq_of_allowed {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) (P : ℚ)
    {p : PPlayer n J} {Ψ : Finset (Trade n J)} (h : Allowed Ψ p) :
    M.u P p Ψ = ∑ x ∈ buys Ψ p, M.value x := by
  have hbz : p.1 = 0 → buys Ψ p = ∅ := by
    intro h0
    ext x
    simp only [buys, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hb
    have : x.buyer.1 = 0 := by rw [hb]; exact h0
    simp [Trade.buyer] at this
  unfold Allowed at h
  unfold PathMarket.u
  split_ifs at h ⊢ with h0 hl
  · rw [hbz h0, Finset.sum_empty]
    have hc : ((sells Ψ p).card : ℚ) ≤ 1 := by exact_mod_cast h
    unfold uFirst
    rw [max_eq_right (by linarith), mul_zero]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hc | hc
    · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty]
      simp [uLast, maxOr0]
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      rw [hx, Finset.sum_singleton]
      simp [uLast, maxOr0]
  · rcases h with ⟨hB, hS⟩ | ⟨hB, hS⟩
    · rw [Finset.card_eq_zero.mp hB, Finset.sum_empty]
      simp [uInterior, Finset.card_eq_zero.mp hS]
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hB
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hS
      rw [hx, Finset.sum_singleton]
      simp [uInterior, maxOr0, hy]
      ring

end TriMarket.Pilot
