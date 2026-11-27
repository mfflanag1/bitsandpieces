import MonotoneSelector.Selector.Defs

/-!
# Lemma L12: `famVal_xkey`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- variables of the cone `K_j`: witness coordinates.

**Proof hint.** `unfold famVal xkey`; `rw [if_pos (by omega)]`; then `(a*32+S)*5+p` has `/5 = a*32+S`, `%5 = p`, and `(a*32+S)/32 = a`, `%32 = S`: `Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`, or `omega` after `Nat.div_add_mod`. `congr 1 <;> omega`-style goals after `simp only`. -/
theorem famVal_xkey (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ)
    (a S p : ℕ) (ha : a < 5) (hS : S < 32) (hp : p < 5) :
    famVal v x (xkey a S p) = x (fin5 a) S (fin5 p) := by
  unfold famVal xkey
  have h1 : ((a * 32 + S) * 5 + p) < 800 := by omega
  rw [if_pos h1]
  have e1 : ((a * 32 + S) * 5 + p) / 5 / 32 = a := by omega
  have e2 : ((a * 32 + S) * 5 + p) / 5 % 32 = S := by omega
  have e3 : ((a * 32 + S) * 5 + p) % 5 = p := by omega
  rw [e1, e2, e3]

end Selector
