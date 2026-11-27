import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L35: `Q_closed`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L35_Q_closed.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `Q_M = 4^M / (2 binom(2M, M))` (note.tex l. 204).

**Proof hint.** Induction on `M ≥ 1`: base `Q 1 = 1 = 4/(2·2)` (`simp [Q]`, `Nat.centralBinom` value by `decide`/`rfl`). Step: `Q (M+1) = Q M * (2M+2)/(2M+1)` (`Finset.prod_Icc_succ_top`) and `Nat.succ_mul_centralBinom_succ`: `(M+1) * C(M+1) = 2(2M+1) C(M)` (cast to `ℚ`); `field_simp`, `ring` (`Nat.centralBinom_pos` for nonzero denominators). -/
theorem Q_closed (M : ℕ) (hM : 1 ≤ M) : Q M = 4 ^ M / (2 * (M.centralBinom : ℚ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h1 : Nat.centralBinom 1 = 2 := by decide
    simp [Q, h1]
    norm_num
  | succ n hn ih =>
    have hC : ((n + 1 : ℕ) : ℚ) * ((Nat.centralBinom (n + 1) : ℕ) : ℚ)
        = 2 * (2 * (n : ℚ) + 1) * ((Nat.centralBinom n : ℕ) : ℚ) := by
      have := Nat.succ_mul_centralBinom_succ n
      exact_mod_cast (by linarith [this] : (n + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n)
    have hCn : (0 : ℚ) < ((Nat.centralBinom n : ℕ) : ℚ) := by exact_mod_cast Nat.centralBinom_pos n
    have hCn1 : (0 : ℚ) < ((Nat.centralBinom (n + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.centralBinom_pos (n + 1)
    have hQ : Q (n + 1) = Q n * (2 * ((n + 1 : ℕ) : ℚ)) / (2 * ((n + 1 : ℕ) : ℚ) - 1) := by
      unfold Q
      rw [prod_Icc_succ_top (by omega)]
      ring
    have h21 : 2 * ((n + 1 : ℕ) : ℚ) - 1 = 2 * (n : ℚ) + 1 := by push_cast; ring
    have hne1 : 2 * ((Nat.centralBinom n : ℕ) : ℚ) * (2 * (n : ℚ) + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hCn.ne') (by positivity)
    have hne2 : 2 * ((Nat.centralBinom (n + 1) : ℕ) : ℚ) ≠ 0 :=
      mul_ne_zero two_ne_zero hCn1.ne'
    rw [hQ, ih, h21, pow_succ, div_mul_eq_mul_div, div_div, div_eq_div_iff hne1 hne2]
    push_cast at hC ⊢
    linear_combination (4 ^ n * 4 : ℚ) * hC

end Coalition
