import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L54: `net_chain_backward`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L54_net_chain_backward.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): a chain of trades extends backward to sector 1 (an interior player who sells must also buy).

**Proof hint.** Mirror of `net_chain_forward`: induction on `x.1.val`. If `x.1 = 0`, done with any `g` through
`x`. Otherwise the seller `(x.1.castSucc, x.2.1)` is interior (`0 < x.1.castSucc < last`), it sells
`x`, so `Allowed` forces `|buys| = 1`: a trade `x' = (x.1 - 1, i', x.2.1) ∈ Ψ`; apply the induction
hypothesis to `x'` and glue `g k = if k ≥ x.1.succ then x.2.2 else g' k`. -/
theorem net_chain_backward {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {Ψ : Finset (Trade n J)}
    (h : ∀ p, Allowed Ψ p) {x : Trade n J} (hx : x ∈ Ψ) :
    ∃ g : PTeam n J, g x.1.castSucc = x.2.1 ∧ g x.1.succ = x.2.2 ∧
      ∀ s : Fin (n + 1), s ≤ x.1 → (s, g s.castSucc, g s.succ) ∈ Ψ := by
  have base : ∀ x : Trade n J, x ∈ Ψ → x.1.val = 0 →
      ∃ g : PTeam n J, g x.1.castSucc = x.2.1 ∧ g x.1.succ = x.2.2 ∧
        ∀ s : Fin (n + 1), s ≤ x.1 → (s, g s.castSucc, g s.succ) ∈ Ψ := by
    intro x hx he
    refine ⟨fun k => if x.1.val < k.val then x.2.2 else x.2.1, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro s hs
      have hs2 : s.val ≤ x.1.val := hs
      have hs' : s = x.1 := Fin.ext (by have := s.isLt; omega)
      subst hs'
      simpa using hx
  have key : ∀ d : ℕ, ∀ x : Trade n J, x ∈ Ψ → x.1.val ≤ d →
      ∃ g : PTeam n J, g x.1.castSucc = x.2.1 ∧ g x.1.succ = x.2.2 ∧
        ∀ s : Fin (n + 1), s ≤ x.1 → (s, g s.castSucc, g s.succ) ∈ Ψ := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      exact base x hx (by omega)
    | succ d ih =>
      intro x hx hd
      by_cases he : x.1.val = 0
      · exact base x hx he
      have hz : x.1.castSucc ≠ 0 := by
        intro h'
        have := congrArg Fin.val h'
        simp only [Fin.coe_castSucc, Fin.val_zero] at this
        omega
      have hl : x.1.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last x.1).ne
      have hA := h (x.1.castSucc, x.2.1)
      unfold Allowed at hA
      rw [if_neg hz, if_neg hl] at hA
      have hsp : 0 < (sells Ψ (x.1.castSucc, x.2.1)).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
      have hbc : (buys Ψ (x.1.castSucc, x.2.1)).card = 1 := by
        rcases hA with ⟨_, h1⟩ | ⟨h1, _⟩
        · omega
        · exact h1
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.1 hbc
      have hx'mem : x' ∈ buys Ψ (x.1.castSucc, x.2.1) := by
        rw [hx']; exact Finset.mem_singleton_self x'
      have hx'Ψ : x' ∈ Ψ := (Finset.mem_filter.1 hx'mem).1
      have hx'buy : x'.buyer = (x.1.castSucc, x.2.1) := (Finset.mem_filter.1 hx'mem).2
      have e1 : x'.1.succ = x.1.castSucc := congrArg Prod.fst hx'buy
      have e2 : x'.2.2 = x.2.1 := congrArg Prod.snd hx'buy
      have hx'lt : x'.1.val + 1 = x.1.val := by
        have := congrArg Fin.val e1
        simp only [Fin.val_succ, Fin.coe_castSucc] at this
        exact this
      obtain ⟨g', hg1, hg2, hr⟩ := ih x' hx'Ψ (by omega)
      have hg1' : g' x.1.castSucc = x.2.1 := by
        have := hg2
        rw [e1, e2] at this
        exact this
      refine ⟨fun k => if x.1.val < k.val then x.2.2 else g' k, ?_, ?_, ?_⟩
      · simp [hg1']
      · simp
      · intro s hs
        rcases hs.eq_or_lt with h' | h'
        · subst h'
          simpa [hg1'] using hx
        · have hlt : s.val < x.1.val := h'
          have hm := hr s (by rw [Fin.le_def]; omega)
          have g1 : (if x.1.val < s.castSucc.val then x.2.2 else g' s.castSucc) = g' s.castSucc :=
            if_neg (by rw [Fin.coe_castSucc]; omega)
          have g2 : (if x.1.val < s.succ.val then x.2.2 else g' s.succ) = g' s.succ :=
            if_neg (by rw [Fin.val_succ]; omega)
          simp only []
          rw [g1, g2]
          exact hm
  exact key x.1.val x hx le_rfl

end TriMarket.Pilot
