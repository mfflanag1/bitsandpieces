import CoalitionSize.Coalition.DefsLadder
import CoalitionSize.Coalition.L36_Q_sq_lower

/-!
# Coalition skeleton lemma L37: `sqrt_le_B`

Group: ladder. Difficulty guess: hard. Uses: Q_sq_lower.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L37_sqrt_le_B.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `B_s ≥ √(s/6)` (the scalar content of `K_3^DP(s) ≥ √(s/6)`, note.tex l. 198).

**Proof hint.** Let `h = (s+1)/2`, `n = s - h ≤ s/2`, `t = √(s/6)`. (i) `((s-1)/s)^n ≥ 1 - n/s ≥ 1/2` (`one_add_mul_le_pow` with `-1/s ≥ -2`). (ii) `Q_h ≥ √(3h+1)/2` from `Q_sq_lower` (`Real.le_sqrt`/`Real.sqrt_le_sqrt`, `Q_h ≥ 0`), and `√(3h+1) ≥ √(3s/2) = 3t` (`2h ≥ s`). (iii) `2h ≤ s+1`. So `B_s - 1 = 2(s-1) Q_h ρ^n/(3h) ≥ 2(s-1)(3t/2)(1/2)/(3h) = (s-1)t/(2h) ≥ (s-1)t/(s+1) = t - 2t/(s+1)`, and `2t ≤ s+1` since `4s/6 ≤ (s+1)^2`. Work in `ℝ` after `push_cast [B]`. -/
private lemma bern_half (s n : ℕ) (hs : 1 ≤ s) (hn : 2 * n ≤ s) :
    (1 / 2 : ℝ) ≤ (((s : ℝ) - 1) / s) ^ n := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := by linarith
  have e : ((s : ℝ) - 1) / s = 1 + -(1 / (s : ℝ)) := by
    rw [sub_div, div_self hspos.ne']
    ring
  have hd : 1 / (s : ℝ) ≤ 1 := by
    rw [div_le_one hspos]
    exact hs1
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (s : ℝ)) by linarith) n
  have hnn : (n : ℝ) * (1 / (s : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hspos]
    have : (2 * n : ℝ) ≤ s := by exact_mod_cast hn
    linarith
  rw [e]
  nlinarith [hb, hnn]

private lemma sqrt_aux (s h : ℕ) (T R : ℝ) (hs : 1 ≤ s) (hA : s ≤ 2 * h) (hB : 2 * h ≤ s + 1)
    (hT0 : 0 ≤ T) (hT2 : (3 * (h : ℝ) + 1) / 4 ≤ T ^ 2) (hR : 1 / 2 ≤ R) :
    Real.sqrt ((s : ℝ) / 6) ≤ 1 + 2 * ((s : ℝ) - 1) * T / (3 * (h : ℝ)) * R := by
  have hh : 1 ≤ h := by omega
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hA' : (s : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hA
  have hB' : 2 * (h : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hB
  set t := Real.sqrt ((s : ℝ) / 6) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (s : ℝ) / 6 := Real.sq_sqrt (by positivity)
  have hT : 3 / 2 * t ≤ T := by
    have hsq : (3 / 2 * t) ^ 2 ≤ T ^ 2 := by
      have e : (3 / 2 * t) ^ 2 = 3 / 8 * (s : ℝ) := by
        rw [mul_pow, ht2]
        ring
      rw [e]
      nlinarith [hT2, hA']
    nlinarith [hsq, hT0, ht0]
  have h2t : 2 * t ≤ (s : ℝ) + 1 := by
    nlinarith [ht2, ht0, hs1, sq_nonneg ((s : ℝ) - 1)]
  have hcore : t - 1 ≤ ((s : ℝ) - 1) * t / ((s : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [h2t]
  have hpos : 0 ≤ 2 * ((s : ℝ) - 1) * T / (3 * (h : ℝ)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hT0
    · linarith
  have hX1 : ((s : ℝ) - 1) * T / (3 * (h : ℝ)) ≤ 2 * ((s : ℝ) - 1) * T / (3 * (h : ℝ)) * R := by
    have := mul_le_mul_of_nonneg_left hR hpos
    have e : 2 * ((s : ℝ) - 1) * T / (3 * (h : ℝ)) * (1 / 2) = ((s : ℝ) - 1) * T / (3 * (h : ℝ)) := by
      ring
    rw [e] at this
    exact this
  have hX2 : ((s : ℝ) - 1) * t / (2 * (h : ℝ)) ≤ ((s : ℝ) - 1) * T / (3 * (h : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ h))
      (by linarith : (0 : ℝ) ≤ 2 * T - 3 * t)]
  have hX3 : ((s : ℝ) - 1) * t / ((s : ℝ) + 1) ≤ ((s : ℝ) - 1) * t / (2 * (h : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) ht0) (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1 - 2 * h)]
  linarith [hX1, hX2, hX3, hcore]

theorem sqrt_le_B (s : ℕ) (hs : 1 ≤ s) : Real.sqrt ((s : ℝ) / 6) ≤ (B s : ℝ) := by
  obtain ⟨hQ2, hQ0⟩ := Q_sq_lower ((s + 1) / 2) (by omega)
  have hQ2' : (3 * (((s + 1) / 2 : ℕ) : ℝ) + 1) / 4 ≤ ((Q ((s + 1) / 2) : ℚ) : ℝ) ^ 2 := by
    have hr := (Rat.cast_le (K := ℝ)).mpr hQ2
    push_cast at hr
    exact hr
  have hQ0' : (0 : ℝ) ≤ ((Q ((s + 1) / 2) : ℚ) : ℝ) := by exact_mod_cast hQ0
  have hA : s ≤ 2 * ((s + 1) / 2) := by omega
  have hB : 2 * ((s + 1) / 2) ≤ s + 1 := by omega
  have hn : 2 * (s - (s + 1) / 2) ≤ s := by omega
  have hR := bern_half s (s - (s + 1) / 2) hs hn
  unfold B
  push_cast
  exact sqrt_aux s ((s + 1) / 2) _ _ hs hA hB hQ0' hQ2' hR

end Coalition
