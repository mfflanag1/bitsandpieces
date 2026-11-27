import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L48: `minType_tail`

Group: hier. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Tail-sum formula: `min_j h_j = Σ_{r=1}^{d0} [min_j h_j ≥ r]` when all types are `≤ d0`.

**Proof hint.** `r ≤ minType H ↔ ∀ j, r ≤ |H j|` (`Finset.le_inf'_iff`). The sum is `#{r ∈ [1,d0] : r ≤ minType H} = minType H` because `minType H ≤ d0` (`Finset.inf'_le`); use `Finset.sum_boole`, `Nat.card_Icc`, filter of `Icc 1 d0` by `r ≤ t` is `Icc 1 t`. -/
theorem minType_tail {k m : ℕ} [NeZero k] (d0 : ℕ) (H : Cfg k m) (hH : ∀ j, (H j).card ≤ d0) :
    (minType H : ℝ) = ∑ r ∈ Icc 1 d0, (if ∀ j, r ≤ (H j).card then (1 : ℝ) else 0) := by
  have hmin : ∀ r : ℕ, (∀ j, r ≤ (H j).card) ↔ r ≤ minType H := fun r => by
    unfold minType
    rw [Finset.le_inf'_iff]
    simp
  have hle : minType H ≤ d0 := by
    unfold minType
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin k))) (hH 0)
  simp only [hmin]
  rw [Finset.sum_boole]
  have hf : (Icc 1 d0).filter (fun r => r ≤ minType H) = Icc 1 (minType H) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf, Nat.card_Icc]
  simp

end Withholding.Skel
