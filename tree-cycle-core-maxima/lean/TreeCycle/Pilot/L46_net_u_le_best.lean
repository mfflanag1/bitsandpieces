import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L46: `net_u_le_best`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L46_net_u_le_best.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): every player's penalised value is at most its largest value, its largest pair value of a purchase (`0` for sector 1).

**Proof hint.** `M.best p ≥ 0` and `M.value x ≤ M.best p` for every trade `x` bought by `p` (`maxOr0`,
`Finset.le_sup'`, `M.nonneg`; note `buys Ψ p ⊆ univ.filter (·.buyer = p)`). Cases of `M.u`:
sector 1: `-P·max(…) ≤ 0`. Sector K: `B = ∅` gives 0; else `-P|B| + P + max_B w ≤ max_B w` as
`|B| ≥ 1`. Interior: if `S = ∅`, `-P|B| ≤ 0`; if `B = ∅`, `-P|S| ≤ 0`; else
`-P(|B|+|S|) + 2P + max_B w ≤ max_B w`. `unfold PathMarket.u uFirst uLast uInterior maxOr0`,
`split_ifs`, `nlinarith`/`linarith` with `Finset.card_pos`. -/
theorem net_u_le_best {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) {P : ℚ}
    (hP : 0 < P) (p : PPlayer n J) (Ψ : Finset (Trade n J)) : M.u P p Ψ ≤ M.best p := by
  have hmaxle : ∀ (B : Finset (Trade n J)) (c : Trade n J → ℚ) (h : ℚ), 0 ≤ h →
      (∀ x ∈ B, c x ≤ h) → maxOr0 B c ≤ h := by
    intro B c h h0 hB
    unfold maxOr0
    split_ifs with hne
    · exact Finset.sup'_le _ _ (fun x hx => hB x hx)
    · exact h0
  have hge : ∀ (B : Finset (Trade n J)) (c : Trade n J → ℚ) (x : Trade n J), x ∈ B →
      c x ≤ maxOr0 B c := by
    intro B c x hx
    have hne : B.Nonempty := ⟨x, hx⟩
    unfold maxOr0
    rw [dif_pos hne]
    exact Finset.le_sup' c hx
  have hbest0 : 0 ≤ M.best p := by
    unfold PathMarket.best maxOr0
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      exact le_trans (M.nonneg x.1 x.2.1 x.2.2) (Finset.le_sup' M.value hx)
    · exact le_rfl
  have hv : ∀ x ∈ buys Ψ p, M.value x ≤ M.best p := by
    intro x hx
    unfold PathMarket.best
    exact hge _ _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  unfold PathMarket.u
  split_ifs with h0 hl
  · unfold uFirst
    have hm : 0 ≤ max ((sells Ψ p).card - 1 : ℚ) 0 := le_max_right _ _
    nlinarith
  · unfold uLast
    by_cases hB : (buys Ψ p).Nonempty
    · have hc : (1:ℚ) ≤ ((buys Ψ p).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr hB
      have hmax : maxOr0 (buys Ψ p) (fun x => P + M.value x) ≤ P + M.best p :=
        hmaxle _ _ _ (by linarith) (fun x hx => by linarith [hv x hx])
      nlinarith
    · have hz : maxOr0 (buys Ψ p) (fun x => P + M.value x) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp [maxOr0]
      have hB0 : ((buys Ψ p).card : ℚ) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp
      rw [hz, hB0]
      linarith
  · unfold uInterior
    by_cases hS : (sells Ψ p).Nonempty
    · rw [if_pos hS]
      by_cases hB : (buys Ψ p).Nonempty
      · have hc1 : (1:ℚ) ≤ ((buys Ψ p).card : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr hB
        have hc2 : (1:ℚ) ≤ ((sells Ψ p).card : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr hS
        have hmax : maxOr0 (buys Ψ p) (fun x => 2 * P + M.value x) ≤ 2 * P + M.best p :=
          hmaxle _ _ _ (by linarith) (fun x hx => by linarith [hv x hx])
        nlinarith
      · have hz : maxOr0 (buys Ψ p) (fun x => 2 * P + M.value x) = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hB]
          simp [maxOr0]
        have hB0 : ((buys Ψ p).card : ℚ) = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hB]
          simp
        have hc2 : (0:ℚ) ≤ ((sells Ψ p).card : ℚ) := Nat.cast_nonneg _
        rw [hz, hB0]
        nlinarith
    · rw [if_neg hS]
      have hc1 : (0:ℚ) ≤ ((buys Ψ p).card : ℚ) := Nat.cast_nonneg _
      have hc2 : (0:ℚ) ≤ ((sells Ψ p).card : ℚ) := Nat.cast_nonneg _
      nlinarith

end TriMarket.Pilot
