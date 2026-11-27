import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L41_piW_sum

/-!
# Lemma L42: `mu_facts`

Group: hier. Difficulty guess: easy. Uses: `piW_sum` (L41_piW_sum).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `μ` is a probability distribution on configurations, supported on types `≤ d0`.

**Proof hint.** Nonneg: `prod_nonneg`. Sum: `Fintype.prod_sum` turns `Π_j Σ_s piW s` into `Σ_H Π_j piW (H j)`; each factor is `1` (`piW_sum`), `prod_const_one`. Support: if some `|H j| > d0`, that factor is `0` (`Finset.prod_eq_zero`). -/
theorem mu_facts {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) :
    (∀ H : Cfg k m, 0 ≤ mu d0 m lam H) ∧ ∑ H : Cfg k m, mu d0 m lam H = 1 ∧
      ∀ H : Cfg k m, mu d0 m lam H ≠ 0 → ∀ j, (H j).card ≤ d0 := by
  obtain ⟨hnn, hsum⟩ := piW_sum d0 m hm lam hlam
  refine ⟨fun H => Finset.prod_nonneg fun j _ => hnn _, ?_, ?_⟩
  · calc ∑ H : Cfg k m, mu d0 m lam H = ∑ H : Cfg k m, ∏ j, piW d0 m lam (H j) := rfl
      _ = ∏ j : Fin k, ∑ s : Finset (Fin m), piW d0 m lam s :=
          (Fintype.prod_sum fun _ s => piW d0 m lam s).symm
      _ = 1 := by simp [hsum]
  · intro H hH j
    by_contra hc
    push_neg at hc
    apply hH
    unfold mu
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by unfold piW; rw [if_neg (not_le.2 hc)])

end Withholding.Skel
