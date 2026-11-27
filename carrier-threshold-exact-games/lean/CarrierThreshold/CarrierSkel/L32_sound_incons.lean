import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L32: `sound_incons`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Soundness of an `incons` certificate: the balance equation has no solution on the support.

**Proof hint.** Sum `(lget p r : ℝ) * heq r` over `r`: the left side is `∑ a ∈ sel, ζ a * ∑ r, (lget p r : ℝ) *
vec a r` (`Finset.mul_sum`, `Finset.sum_comm`), and each inner sum is the cast of `0` (`hp.1 a
((hsel a).1 ha)`, `push_cast`). The right side is the cast of `∑ r, lget p r * c r ≠ 0` (`hp.2`,
`Rat.cast_injective`/`exact_mod_cast`). -/
theorem sound_incons {L : ℕ} (vec : Fin L → Fin 3 → ℤ) (c : Fin 3 → ℤ) (i j k : Fin L) (p : List ℚ)
    (hp : InconsOK vec c i j k p) (sel : Finset (Fin L)) (hsel : ∀ a, a ∈ sel ↔ inSel i j k a)
    (ζ : Fin L → ℝ) (heq : ∀ r, ∑ a ∈ sel, ζ a * (vec a r : ℝ) = c r) : False := by
  obtain ⟨hp1, hp2⟩ := hp
  apply hp2
  have h1 : ∑ r, (lget p r : ℝ) * (c r : ℝ) = 0 := by
    calc ∑ r, (lget p r : ℝ) * (c r : ℝ)
        = ∑ r, (lget p r : ℝ) * ∑ a ∈ sel, ζ a * (vec a r : ℝ) :=
          Finset.sum_congr rfl fun r _ => by rw [heq r]
      _ = ∑ a ∈ sel, ζ a * ∑ r, (lget p r : ℝ) * (vec a r : ℝ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hq := hp1 a ((hsel a).1 ha)
          have h2 : ∑ r, (lget p r : ℝ) * (vec a r : ℝ) = 0 := by exact_mod_cast hq
          rw [h2, mul_zero]
  exact_mod_cast h1

end CarrierSkel
