import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L31: `sound_dep`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Soundness of a `dep` certificate: it contradicts independence of the support.

**Proof hint.** Apply `hind` to `y' a = (lget y a : ℝ)`. For each `r`, `∑ a ∈ sel, y' a * vec a r = ((∑ a, (if
inSel i j k a then lget y a else 0) * vec a r : ℚ) : ℝ)` (rewrite `sel = univ.filter (inSel i j
k)` via `hsel` and `Finset.ext`, then `Finset.sum_filter`, `ite_mul`, `push_cast`), which is `0`
by `hy.2 r`. Then `hy.1` gives `a ∈ sel` with `lget y a ≠ 0` but `(lget y a : ℝ) = 0`
(`Rat.cast_eq_zero`). -/
theorem sound_dep {L : ℕ} (vec : Fin L → Fin 3 → ℤ) (i j k : Fin L) (y : List ℚ)
    (hy : DepOK vec i j k y) (sel : Finset (Fin L)) (hsel : ∀ a, a ∈ sel ↔ inSel i j k a)
    (hind : ∀ y' : Fin L → ℝ, (∀ r, ∑ a ∈ sel, y' a * (vec a r : ℝ) = 0) →
      ∀ a ∈ sel, y' a = 0) : False := by
  obtain ⟨⟨a0, ha0, hne⟩, hz⟩ := hy
  have hs : sel = Finset.univ.filter (fun a => inSel i j k a) := by
    ext a
    simp [hsel]
  have hsum : ∀ r, ∑ a ∈ sel, (lget y a : ℝ) * (vec a r : ℝ) = 0 := by
    intro r
    have hq2 : ∑ a, (if inSel i j k a then (lget y a : ℝ) * (vec a r : ℝ) else 0)
        = ((∑ a, (if inSel i j k a then lget y a else 0) * (vec a r : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hs, Finset.sum_filter, hq2, hz r, Rat.cast_zero]
  have h1 : (lget y a0 : ℝ) = 0 := hind (fun a => (lget y a : ℝ)) hsum a0 ((hsel a0).2 ha0)
  exact hne (by exact_mod_cast h1)

end CarrierSkel
