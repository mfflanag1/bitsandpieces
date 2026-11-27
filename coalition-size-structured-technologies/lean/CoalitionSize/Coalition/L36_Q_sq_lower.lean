import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L36: `Q_sq_lower`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L36_Q_sq_lower.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `Q_M^2 ≥ (3M+1)/4`, i.e. `Q_M ≥ ½√(3M+1)` (note.tex l. 204).

**Proof hint.** Induction on `M ≥ 1`: base `1 ≤ 1`. Step: `Q (M+1)^2 = Q M^2 * (2M+2)^2/(2M+1)^2` and `(3M+1)(2M+2)^2 - (3M+4)(2M+1)^2 = M ≥ 0`. `Q M ≥ 0`: `Finset.prod_nonneg`, each factor `2m/(2m-1) ≥ 0` for `m ≥ 2` (`div_nonneg`). `rw [div_le_iff₀]`, `nlinarith`. -/
theorem Q_sq_lower (M : ℕ) (hM : 1 ≤ M) : (3 * (M : ℚ) + 1) / 4 ≤ Q M ^ 2 ∧ 0 ≤ Q M := by
  have hnn : ∀ N : ℕ, 0 ≤ Q N := by
    intro N
    unfold Q
    apply prod_nonneg
    intro m hm
    simp only [mem_Icc] at hm
    have h2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm.1
    apply div_nonneg <;> linarith
  refine ⟨?_, hnn M⟩
  induction M, hM using Nat.le_induction with
  | base =>
    have h1 : Q 1 = 1 := by
      unfold Q
      simp
    rw [h1]
    norm_num
  | succ n hn ih =>
    have hQ : Q (n + 1) = Q n * (2 * ((n + 1 : ℕ) : ℚ)) / (2 * ((n + 1 : ℕ) : ℚ) - 1) := by
      unfold Q
      rw [prod_Icc_succ_top (by omega)]
      ring
    have h21 : 2 * ((n + 1 : ℕ) : ℚ) - 1 = 2 * (n : ℚ) + 1 := by push_cast; ring
    obtain ⟨t, ht⟩ : ∃ t : ℚ, t = 2 * ((n + 1 : ℕ) : ℚ) / (2 * (n : ℚ) + 1) := ⟨_, rfl⟩
    have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have hQt : Q (n + 1) = Q n * t := by
      rw [hQ, h21, ht]
      ring
    have hts : t * (2 * (n : ℚ) + 1) = 2 * ((n + 1 : ℕ) : ℚ) := by
      rw [ht, div_mul_cancel₀ _ hne]
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hpoly : (3 * (n : ℚ) + 4) * (2 * (n : ℚ) + 1) ^ 2 ≤ (3 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) ^ 2 := by
      nlinarith
    have h2 : (3 * (n : ℚ) + 4) * (2 * (n : ℚ) + 1) ^ 2 ≤ ((3 * (n : ℚ) + 1) * t ^ 2) * (2 * (n : ℚ) + 1) ^ 2 := by
      calc (3 * (n : ℚ) + 4) * (2 * (n : ℚ) + 1) ^ 2 ≤ (3 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) ^ 2 := hpoly
        _ = (3 * (n : ℚ) + 1) * (t * (2 * (n : ℚ) + 1)) ^ 2 := by
          rw [hts]
          push_cast
          ring
        _ = ((3 * (n : ℚ) + 1) * t ^ 2) * (2 * (n : ℚ) + 1) ^ 2 := by ring
    have h3 : 3 * (n : ℚ) + 4 ≤ (3 * (n : ℚ) + 1) * t ^ 2 :=
      le_of_mul_le_mul_right h2 (by positivity)
    have h4 : (3 * (n : ℚ) + 1) / 4 * t ^ 2 ≤ Q n ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right ih (sq_nonneg t)
    rw [hQt, mul_pow]
    push_cast
    nlinarith [h3, h4]

end Coalition
