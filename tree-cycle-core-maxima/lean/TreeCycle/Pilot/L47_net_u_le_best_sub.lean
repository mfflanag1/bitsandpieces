import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L47: `net_u_le_best_sub`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L47_net_u_le_best_sub.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): on a set that is not allowed, a player's value is at least `P` below its largest value.

**Proof hint.** Same facts as `net_u_le_best`. Sector 1 with `|S| ≥ 2`: `-P(|S|-1) ≤ -P ≤ best - P`. Sector K
with `|B| ≥ 2`: `-P|B| + P + max ≤ max - P`. Interior, not `(0,0)` and not `(1,1)`: if `S = ∅` then
`B ≠ ∅` and `-P|B| ≤ -P`; if `B = ∅` then `-P|S| ≤ -P`; else `|B| + |S| ≥ 3` and
`-P(|B|+|S|) + 2P + max ≤ max - P`. `unfold Allowed at hp`; `split_ifs at hp ⊢`; `omega`-style
card facts then `nlinarith`. -/
theorem net_u_le_best_sub {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) {P : ℚ}
    (hP : 0 < P) (p : PPlayer n J) (Ψ : Finset (Trade n J)) (hp : ¬ Allowed Ψ p) :
    M.u P p Ψ ≤ M.best p - P := by
  have hmaxle : ∀ (B : Finset (Trade n J)) (c : Trade n J → ℚ) (h : ℚ), 0 ≤ h →
      (∀ x ∈ B, c x ≤ h) → maxOr0 B c ≤ h := by
    intro B c h h0 hB
    unfold maxOr0
    split_ifs with hne
    · exact Finset.sup'_le _ _ (fun x hx => hB x hx)
    · exact h0
  have hbest0 : 0 ≤ M.best p := by
    unfold PathMarket.best maxOr0
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      exact le_trans (M.nonneg x.1 x.2.1 x.2.2) (Finset.le_sup' M.value hx)
    · exact le_rfl
  have hv : ∀ x ∈ buys Ψ p, M.value x ≤ M.best p := by
    intro x hx
    unfold PathMarket.best
    have hne : (univ.filter fun x : Trade n J => x.buyer = p).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
    unfold maxOr0
    rw [dif_pos hne]
    exact Finset.le_sup' M.value (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  unfold PathMarket.u
  unfold Allowed at hp
  split_ifs at hp ⊢ with h0 hl
  · unfold uFirst
    have hc : (2:ℚ) ≤ ((sells Ψ p).card : ℚ) := by
      have : 2 ≤ (sells Ψ p).card := by omega
      exact_mod_cast this
    have hm : (1:ℚ) ≤ max ((sells Ψ p).card - 1 : ℚ) 0 := le_max_of_le_left (by linarith)
    nlinarith
  · unfold uLast
    have hc : (2:ℚ) ≤ ((buys Ψ p).card : ℚ) := by
      have : 2 ≤ (buys Ψ p).card := by omega
      exact_mod_cast this
    have hmax : maxOr0 (buys Ψ p) (fun x => P + M.value x) ≤ P + M.best p := by
      apply hmaxle _ _ _ (by linarith)
      intro x hx
      linarith [hv x hx]
    nlinarith
  · unfold uInterior
    by_cases hS : (sells Ψ p).Nonempty
    · rw [if_pos hS]
      have hSpos : (1:ℚ) ≤ ((sells Ψ p).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr hS
      by_cases hB : (buys Ψ p).Nonempty
      · have hBpos : (1:ℚ) ≤ ((buys Ψ p).card : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr hB
        have hsum : 3 ≤ (buys Ψ p).card + (sells Ψ p).card := by
          have hB1 : 1 ≤ (buys Ψ p).card := Finset.card_pos.mpr hB
          have hS1 : 1 ≤ (sells Ψ p).card := Finset.card_pos.mpr hS
          by_contra hlt
          exact hp (by omega)
        have hc : (3:ℚ) ≤ ((buys Ψ p).card : ℚ) + ((sells Ψ p).card : ℚ) := by
          exact_mod_cast hsum
        have hmax : maxOr0 (buys Ψ p) (fun x => 2 * P + M.value x) ≤ 2 * P + M.best p := by
          apply hmaxle _ _ _ (by linarith)
          intro x hx
          linarith [hv x hx]
        nlinarith
      · have hz : maxOr0 (buys Ψ p) (fun x => 2 * P + M.value x) = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hB]
          simp [maxOr0]
        have hB0 : ((buys Ψ p).card : ℚ) = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hB]
          simp
        rw [hz, hB0]
        nlinarith
    · rw [if_neg hS]
      have hSc : (sells Ψ p).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
      have hBpos : 1 ≤ (buys Ψ p).card := by
        by_contra hlt
        exact hp (Or.inl ⟨by omega, hSc⟩)
      have hBc : (1:ℚ) ≤ ((buys Ψ p).card : ℚ) := by exact_mod_cast hBpos
      nlinarith

end TriMarket.Pilot
