import MonotoneSelector.Selector.Defs

/-!
# Lemma L13: `famVal_vkey`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- variables of the cone `K_j`: worths.

**Proof hint.** `unfold famVal vkey`; `rw [if_neg (by omega)]`; `800 + a*32 + U - 800 = a*32+U`, then `/32 = a`, `%32 = U` (`omega`-provable equalities, used via `congr`/`show`). -/
theorem famVal_vkey (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ)
    (a U : ℕ) (ha : a < 5) (hU : U < 32) :
    famVal v x (vkey a U) = v (fin5 a) (ofMask U) := by
  unfold famVal vkey
  have h1 : ¬ (800 + a * 32 + U < 800) := by omega
  rw [if_neg h1]
  have e1 : (800 + a * 32 + U - 800) / 32 = a := by omega
  have e2 : (800 + a * 32 + U - 800) % 32 = U := by omega
  rw [e1, e2]

end Selector
