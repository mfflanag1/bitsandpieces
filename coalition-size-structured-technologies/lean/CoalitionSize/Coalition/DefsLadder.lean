import Mathlib

/-!
# Coalition skeleton: the scalar ladder of `thm:arity3` (frozen, no proofs)

note.tex l. 197–227 (P9 Theorem 5.1 and Corollary 5.4). Only the scalar part is here: the
ladder inequalities, their optimisation over the ladder length, and the numbers `Q_M`, `B_s`.
-/

namespace Coalition

open Finset

/-- `Q_M = ∏_{m=2}^{M} 2m/(2m-1)` (note.tex l. 204). `Q 0 = Q 1 = 1`. -/
def Q (M : ℕ) : ℚ := ∏ m ∈ Icc 2 M, (2 * m : ℚ) / (2 * m - 1)

/-- `B_s = 1 + 2(s-1) Q_h / (3h) · ((s-1)/s)^(s-h)` with `h = ⌈s/2⌉ = (s+1)/2`
(note.tex l. 206–207). For `s = 1` this is `1`. -/
def B (s : ℕ) : ℚ :=
  1 + 2 * ((s : ℚ) - 1) * Q ((s + 1) / 2) / (3 * (((s + 1) / 2 : ℕ) : ℚ)) *
    (((s : ℚ) - 1) / s) ^ (s - (s + 1) / 2)

/-- Number of old active owners protected with the restored owner at rung `m` when coalitions
have size at most `s`: `a_m = min(s-1, 2m-2)` (note.tex l. 224–225). -/
def lad (s m : ℕ) : ℕ := min (s - 1) (2 * (m - 1))

/-- `P_{M,s} = ∏_{m=2}^{M} a_m/(a_m+1)` (`ladder_table.py`, `B_bruteforce`). -/
def ladP (M s : ℕ) : ℚ := ∏ m ∈ Icc 2 M, (lad s m : ℚ) / (lad s m + 1)

/-- The ladder bound of length `M` for coalition size `s`: `1 + 2(M-1)/3 · P_{M,s}`. -/
def ladderVal (M s : ℕ) : ℚ := 1 + 2 * ((M : ℚ) - 1) / 3 * ladP M s

end Coalition
