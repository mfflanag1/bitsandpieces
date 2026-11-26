import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L53: `net_chain_forward`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L53_net_chain_forward.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): a chain of trades extends forward to sector `K` (an interior player who buys must also sell).

**Proof hint.** Induction on `m = n - x.1` (or strong induction on `n + 1 - x.1.val`). If `x.1.succ = last`,
take `f` with `f x.1.castSucc = x.2.1`, `f x.1.succ = x.2.2` (e.g. `Function.update`/`if`).
Otherwise the buyer `(x.1.succ, x.2.2)` is interior and `x ∈ buys Ψ _`, so `Allowed` forces
`|sells| = 1`: a trade `x' = (x.1 + 1, x.2.2, j') ∈ Ψ` (`Finset.card_eq_one`). Apply the induction
hypothesis to `x'` and glue: new `f k = if k ≤ x.1.castSucc then (x.2.1) else f' k`. -/
theorem net_chain_forward {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {Ψ : Finset (Trade n J)}
    (h : ∀ p, Allowed Ψ p) {x : Trade n J} (hx : x ∈ Ψ) :
    ∃ f : PTeam n J, f x.1.castSucc = x.2.1 ∧ f x.1.succ = x.2.2 ∧
      ∀ s : Fin (n + 1), x.1 ≤ s → (s, f s.castSucc, f s.succ) ∈ Ψ := by
  have base : ∀ x : Trade n J, x ∈ Ψ → x.1.val = n →
      ∃ f : PTeam n J, f x.1.castSucc = x.2.1 ∧ f x.1.succ = x.2.2 ∧
        ∀ s : Fin (n + 1), x.1 ≤ s → (s, f s.castSucc, f s.succ) ∈ Ψ := by
    intro x hx he
    refine ⟨fun k => if k.val ≤ x.1.val then x.2.1 else x.2.2, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro s hs
      have hs2 : x.1.val ≤ s.val := hs
      have hs' : s = x.1 := Fin.ext (by have := s.isLt; omega)
      subst hs'
      simpa using hx
  have key : ∀ d : ℕ, ∀ x : Trade n J, x ∈ Ψ → n ≤ x.1.val + d →
      ∃ f : PTeam n J, f x.1.castSucc = x.2.1 ∧ f x.1.succ = x.2.2 ∧
        ∀ s : Fin (n + 1), x.1 ≤ s → (s, f s.castSucc, f s.succ) ∈ Ψ := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      exact base x hx (by have := x.1.isLt; omega)
    | succ d ih =>
      intro x hx hd
      by_cases he : x.1.val = n
      · exact base x hx he
      have hlast : x.1.succ ≠ Fin.last (n + 1) := fun h' => by
        have := congrArg Fin.val h'
        rw [Fin.val_succ, Fin.val_last] at this
        omega
      have hA := h (x.1.succ, x.2.2)
      unfold Allowed at hA
      rw [if_neg (Fin.succ_ne_zero x.1), if_neg hlast] at hA
      have hbc : 0 < (buys Ψ (x.1.succ, x.2.2)).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
      have hsc : (sells Ψ (x.1.succ, x.2.2)).card = 1 := by
        rcases hA with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.1 hsc
      have hx'mem : x' ∈ sells Ψ (x.1.succ, x.2.2) := by
        rw [hx']; exact Finset.mem_singleton_self x'
      have hx'Ψ : x' ∈ Ψ := (Finset.mem_filter.1 hx'mem).1
      have hx'sell : x'.seller = (x.1.succ, x.2.2) := (Finset.mem_filter.1 hx'mem).2
      have e1 : x'.1.castSucc = x.1.succ := congrArg Prod.fst hx'sell
      have e2 : x'.2.1 = x.2.2 := congrArg Prod.snd hx'sell
      have hx'lt : x'.1.val = x.1.val + 1 := by
        have := congrArg Fin.val e1
        simp only [Fin.coe_castSucc, Fin.val_succ] at this
        exact this
      obtain ⟨f', hf1, _, hr⟩ := ih x' hx'Ψ (by omega)
      have hf2' : f' x.1.succ = x.2.2 := by
        have := hf1
        rw [e1, e2] at this
        exact this
      refine ⟨fun k => if k.val ≤ x.1.val then x.2.1 else f' k, ?_, ?_, ?_⟩
      · simp
      · simp [hf2']
      · intro s hs
        rcases hs.eq_or_lt with h' | h'
        · subst h'
          simpa [hf2'] using hx
        · have hlt : x.1.val < s.val := h'
          have hm := hr s (by rw [Fin.le_def]; omega)
          have g1 : (if s.castSucc.val ≤ x.1.val then x.2.1 else f' s.castSucc) = f' s.castSucc :=
            if_neg (by rw [Fin.coe_castSucc]; omega)
          have g2 : (if s.succ.val ≤ x.1.val then x.2.1 else f' s.succ) = f' s.succ :=
            if_neg (by rw [Fin.val_succ]; omega)
          simp only []
          rw [g1, g2]
          exact hm
  exact key (n - x.1.val) x hx (by have := x.1.isLt; omega)

end TriMarket.Pilot
