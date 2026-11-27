import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.L62_sum_padAlloc
import CarrierThreshold.CarrierSkel.L64_padAlloc_mem_core

/-!
# Lemma L65: `exact_padGame`

Group: pad. Difficulty guess: easy. Uses: `sum_padAlloc` (L62_sum_padAlloc), `padAlloc_mem_core` (L64_padAlloc_mem_core).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Null padding preserves exactness (note.md l. 71).

**Proof hint.** `w ∅ = 0` from `hw ∅`. For `T`, take `x` tight at `restr h T`; `padAlloc x` is in the padded
core (`padAlloc_mem_core`) and `∑_T padAlloc x = ∑_{restr h T} x = w (restr h T)`
(`sum_padAlloc`). -/
theorem exact_padGame {m n : ℕ} (h : m ≤ n) {w : Finset (Fin m) → ℝ} (hw : Exact w) :
    Exact (padGame h w) := by
  obtain ⟨x0, -, h0⟩ := hw ∅
  have hw0 : w ∅ = 0 := by
    rw [← h0]
    simp
  intro T
  obtain ⟨x, hxc, hxs⟩ := hw (restr h T)
  exact ⟨padAlloc x, (padAlloc_mem_core h hw0 x).2 hxc, (sum_padAlloc h x T).trans hxs⟩

end CarrierSkel
