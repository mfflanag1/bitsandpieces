import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.L63_core_padGame

/-!
# Lemma L64: `padAlloc_mem_core`

Group: pad. Difficulty guess: easy. Uses: `core_padGame` (L63_core_padGame).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Zero extension maps the core onto the core of the padded game.

**Proof hint.** `core_padGame`; `padAlloc x j = 0` for `m ≤ j.val` (`dif_neg`, `not_lt`) and `padAlloc x
(Fin.castLE h i) = x i`. -/
theorem padAlloc_mem_core {m n : ℕ} (h : m ≤ n) {w : Finset (Fin m) → ℝ} (hw0 : w ∅ = 0)
    (x : Fin m → ℝ) : (padAlloc x : Fin n → ℝ) ∈ Core (padGame h w) ↔ x ∈ Core w := by
  have hpad : (fun i => padAlloc x (Fin.castLE h i)) = x :=
    funext fun i => by simp [padAlloc]
  rw [core_padGame h hw0, hpad]
  constructor
  · exact fun hh => hh.2
  · intro hx
    exact ⟨fun j hj => by simp [padAlloc, not_lt.2 hj], hx⟩

end CarrierSkel
