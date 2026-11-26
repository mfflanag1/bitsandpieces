import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon
import TreeCycle.Pilot.L53_net_chain_forward
import TreeCycle.Pilot.L54_net_chain_backward

/-!
# Pilot lemma L55: `net_eq_biUnion`

Group: network. Difficulty guess: medium. Uses: `net_chain_forward` (L53_net_chain_forward), `net_chain_backward` (L54_net_chain_backward).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L55_net_eq_biUnion.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): if every player is on an allowed set, the trades decompose into complete teams (chains from sector 1 to sector `K`).

**Proof hint.** `⊇`: by definition of `teamsOf` every `(s, t s.cs, t s.succ)` is in `Ψ`. `⊆`: for `x ∈ Ψ` take `f`
(`net_chain_forward`) and `g` (`net_chain_backward`) and `t k = if k ≤ x.1.castSucc then g k else f k`.
Check `t ∈ teamsOf Ψ`: for `s < x.1` both ends use `g`; for `s > x.1` both use `f`; for `s = x.1`
the trade is `(x.1, g x.1.cs, f x.1.succ) = x`. And `x ∈ teamTrades t` (`Finset.mem_image`,
`Fin.castSucc_lt_succ`, `Fin.le_def`, `omega`). -/
theorem net_eq_biUnion {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {Ψ : Finset (Trade n J)}
    (h : ∀ p, Allowed Ψ p) : Ψ = (teamsOf Ψ).biUnion teamTrades := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    obtain ⟨f, hf1, hf2, hfr⟩ := net_chain_forward h hx
    obtain ⟨g, hg1, hg2, hgr⟩ := net_chain_backward h hx
    refine ⟨fun k => if k ≤ x.1.castSucc then g k else f k, ?_, ?_⟩
    · unfold teamsOf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun s => ?_⟩
      dsimp only
      rcases lt_trichotomy s x.1 with hlt | heq | hgt
      · have h1 : s.castSucc ≤ x.1.castSucc := by
          rw [Fin.le_def, Fin.coe_castSucc, Fin.coe_castSucc]
          rw [Fin.lt_def] at hlt
          omega
        have h2 : s.succ ≤ x.1.castSucc := by
          rw [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]
          rw [Fin.lt_def] at hlt
          omega
        rw [if_pos h1, if_pos h2]
        exact hgr s hlt.le
      · subst heq
        have h2 : ¬ (x.1.succ ≤ x.1.castSucc) := by
          rw [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]
          omega
        rw [if_pos le_rfl, if_neg h2, hg1, hf2]
        exact hx
      · have hgt' : x.1.val < s.val := hgt
        have h1 : ¬ (s.castSucc ≤ x.1.castSucc) := by
          rw [Fin.le_def, Fin.coe_castSucc, Fin.coe_castSucc]
          omega
        have h2 : ¬ (s.succ ≤ x.1.castSucc) := by
          rw [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]
          omega
        rw [if_neg h1, if_neg h2]
        exact hfr s hgt.le
    · unfold teamTrades
      refine Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, ?_⟩
      dsimp only
      rw [if_pos le_rfl, hg1]
      have h2 : ¬ (x.1.succ ≤ x.1.castSucc) := by
        rw [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]
        omega
      rw [if_neg h2, hf2]
  · intro hx
    obtain ⟨t, ht, hx⟩ := hx
    unfold teamTrades at hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 ht).2 s

end TriMarket.Pilot
