import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L48_minType_tail
import WithholdingNetworks.Skel.L49_prob_all_ge
import WithholdingNetworks.Skel.L42_mu_facts

/-!
# Lemma L50: `ET_eq`

Group: hier. Difficulty guess: medium. Uses: `minType_tail` (L48_minType_tail), `prob_all_ge` (L49_prob_all_ge), `mu_facts` (L42_mu_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `E T = 𝒯` (tail-sum formula, paper l. 1961–1962 and eq. `dag:mean`).

**Proof hint.** `Ex (Tv) = m Σμ + (m-1) Σ_H μ(H) minType H`; on the support use `minType_tail` (off the support `μ = 0`, `mu_facts`), swap sums (`sum_comm`, `mul_sum`) and apply `prob_all_ge` for each `r ∈ [1, d0]`. -/
theorem ET_eq {k : ℕ} [NeZero k] (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) :
    Ex d0 m lam (Tv (k := k) (m := m)) = Tcal d0 m k lam := by
  obtain ⟨_, hsum, hsupp⟩ := mu_facts (k := k) d0 m hm lam hlam
  have hpt : ∀ H : Cfg k m, mu d0 m lam H * minType H =
      ∑ r ∈ Icc 1 d0, mu d0 m lam H * (if ∀ j, r ≤ (H j).card then (1 : ℝ) else 0) := by
    intro H
    by_cases hz : mu d0 m lam H = 0
    · simp [hz]
    · have hH : ∀ j, (H j).card ≤ d0 := fun j => hsupp H hz j
      rw [← Finset.mul_sum, minType_tail d0 H hH]
  unfold Ex Tv Tcal
  have e1 : ∑ H : Cfg k m, mu d0 m lam H * (m + ((m : ℝ) - 1) * (minType H : ℝ)) =
      (m : ℝ) * ∑ H : Cfg k m, mu d0 m lam H + ((m : ℝ) - 1) *
        ∑ H : Cfg k m, mu d0 m lam H * (minType H : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    ring
  have e2 : ∑ H : Cfg k m, mu d0 m lam H * (minType H : ℝ) =
      ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k := by
    simp only [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact prob_all_ge d0 m hm lam hlam r (Finset.mem_Icc.1 hr).1
  rw [e1, hsum, e2]
  ring

end Withholding.Skel
