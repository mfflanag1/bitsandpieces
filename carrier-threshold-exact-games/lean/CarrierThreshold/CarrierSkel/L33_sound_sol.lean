import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L33: `sound_sol`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Soundness of a `sol` certificate: on an independent support the solution is unique, so it equals
the certified rational vector.

**Proof hint.** Apply `hind` to `y a = ζ a - lget z a`. `∑ a ∈ sel, (lget z a : ℝ) * vec a r = c r` is the cast
of `hz r` (as in `sound_dep`: `sel = univ.filter (inSel i j k)`, `Finset.sum_filter`,
`push_cast`). Subtract (`Finset.sum_sub_distrib`, `sub_mul`) and use `heq r`; conclude with
`sub_eq_zero`. -/
theorem sound_sol {L : ℕ} (vec : Fin L → Fin 3 → ℤ) (c : Fin 3 → ℤ) (i j k : Fin L) (z : List ℚ)
    (hz : SolOK vec c i j k z) (sel : Finset (Fin L)) (hsel : ∀ a, a ∈ sel ↔ inSel i j k a)
    (ζ : Fin L → ℝ) (heq : ∀ r, ∑ a ∈ sel, ζ a * (vec a r : ℝ) = c r)
    (hind : ∀ y : Fin L → ℝ, (∀ r, ∑ a ∈ sel, y a * (vec a r : ℝ) = 0) → ∀ a ∈ sel, y a = 0) :
    ∀ a ∈ sel, ζ a = (lget z a : ℝ) := by
  have hs : sel = Finset.univ.filter (fun a => inSel i j k a) := by
    ext a
    simp [hsel]
  have hz' : ∀ r, ∑ a ∈ sel, (lget z a : ℝ) * (vec a r : ℝ) = (c r : ℝ) := by
    intro r
    have hq2 : ∑ a, (if inSel i j k a then (lget z a : ℝ) * (vec a r : ℝ) else 0)
        = ((∑ a, (if inSel i j k a then lget z a else 0) * (vec a r : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hs, Finset.sum_filter, hq2, hz r, Rat.cast_intCast]
  intro a ha
  have key : ζ a - (lget z a : ℝ) = 0 :=
    hind (fun a => ζ a - (lget z a : ℝ)) (fun r => by
      simp only [sub_mul, Finset.sum_sub_distrib, heq r, hz' r, sub_self]) a ha
  exact sub_eq_zero.mp key

end CarrierSkel
