import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L47_gm_mem_core_iff

/-!
# Gaps lemma L51: `gm_shift_mem_core`

Group: graph. Difficulty guess: medium. Uses: `gm_mem_core_iff` (L47_gm_mem_core_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L51_gm_shift_mem_core.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Shifting payoffs by a sector-constant vector `δ` with `Σ_u δ_u = 0` keeps team payoffs and the total (as in `lem:transfer`(b), paper l. 718–722).

**Proof hint.** `gpay (p + δ) t = gpay p t + ∑ u, δ u = gpay p t` (`gpay`, `Finset.sum_add_distrib`); `∑ i, (p i + δ i.1) = ∑ p + Fintype.card J • ∑ u, δ u = ∑ p` (`Finset.sum_add_distrib`, `Fintype.sum_prod_type`, `Finset.sum_const`, `Finset.sum_comm`). Then `gm_mem_core_iff`. -/
theorem gm_shift_mem_core {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) {p : V × J → ℝ} (hp : p ∈ M.core) (δ : V → ℝ)
    (hδ : ∑ u, δ u = 0) (hnn : ∀ i, 0 ≤ p i + δ i.1) : (fun i => p i + δ i.1) ∈ M.core := by
  obtain ⟨_, hw, hsum⟩ := (gm_mem_core_iff M p).1 hp
  have hz : ∑ i : V × J, δ i.1 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hδ, mul_zero]
  refine (gm_mem_core_iff M _).2 ⟨hnn, fun t => ?_, ?_⟩
  · have hg : gpay (fun i => p i + δ i.1) t = gpay p t + ∑ u, δ u := by
      simp only [gpay, Finset.sum_add_distrib]
    rw [hg, hδ, add_zero]
    exact hw t
  · show ∑ i, (p i + δ i.1) = M.v univ
    rw [Finset.sum_add_distrib, hz, add_zero]
    exact hsum

end TriMarket.Gaps
