import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L31: `prod_head`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L31_prod_head.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `∏_{m=2}^{h} (2m-2)/(2m-1) = Q_h / h`.

**Proof hint.** Induction on `h ≥ 1` (`Nat.le_induction`): base `h = 1` both sides `1` (`simp [Q]`). Step: `Finset.prod_Icc_succ_top` on both products; `Q (h+1) = Q h * (2h+2)/(2h+1)`; the new factor `2h/(2h+1)` and `(Q h / h) * 2h/(2h+1) = Q h * (2h+2)/(2h+1) / (h+1)`; `push_cast`, `field_simp`, `ring`. -/
theorem prod_head (h : ℕ) (hh : 1 ≤ h) :
    ∏ m ∈ Icc 2 h, ((2 * (m - 1) : ℕ) : ℚ) / (((2 * (m - 1) : ℕ) : ℚ) + 1) = Q h / h := by
  induction h, hh using Nat.le_induction with
  | base =>
    simp [Q, Finset.Icc_eq_empty (by norm_num : ¬ (2:ℕ) ≤ 1)]
  | succ k hk ih =>
    have hQ : Q (k+1) = Q k * (2 * ((k:ℚ)+1)) / (2 * ((k:ℚ)+1) - 1) := by
      unfold Q
      rw [Finset.prod_Icc_succ_top (show 2 ≤ k + 1 by omega)]
      push_cast
      ring
    have hk0 : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk' : (0:ℚ) ≤ k := Nat.cast_nonneg k
    have h2 : 2 * ((k:ℚ)+1) - 1 ≠ 0 := (by linarith : (0:ℚ) < 2 * ((k:ℚ)+1) - 1).ne'
    rw [Finset.prod_Icc_succ_top (show 2 ≤ k + 1 by omega), ih, hQ]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

end Coalition
