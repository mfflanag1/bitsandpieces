import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L29: `lad_prod`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L29_lad_prod.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The ladder recursion `(a_m+1) q_m ≥ a_m q_{m-1}` with seed `3 q_1 ≥ 1` gives `q_m ≥ P_{m,s}/3` (note.tex l. 219–225).

**Proof hint.** Induction on `m` from `1` (`Nat.le_induction`). Base: `ladP 1 s = 1` (`Icc 2 1 = ∅`, `simp [ladP]`). Step `m → m+1` (`m+1 ≤ M`): `ladP (m+1) s = ladP m s * (a/(a+1))` with `a = lad s (m+1)` (`Finset.prod_Icc_succ_top`, `2 ≤ m+1`); `step (m+1)` gives `q (m+1) ≥ a/(a+1) * q m` (`le_div_iff₀`, `a + 1 > 0`), and `a/(a+1) ≥ 0`; `push_cast` and `nlinarith`/`gcongr`. -/
theorem lad_prod (s M : ℕ) (q : ℕ → ℝ) (seed : 1 ≤ 3 * q 1)
    (step : ∀ m, 2 ≤ m → m ≤ M → (lad s m : ℝ) * q (m - 1) ≤ ((lad s m : ℝ) + 1) * q m) :
    ∀ m, 1 ≤ m → m ≤ M → (ladP m s : ℝ) / 3 ≤ q m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    have h1 : ladP 1 s = 1 := by
      unfold ladP
      rw [Finset.Icc_eq_empty (by norm_num : ¬ (2:ℕ) ≤ 1)]
      simp
    rw [h1]
    push_cast
    linarith
  | succ k hk ih =>
    intro hkM
    have ih' := ih (by omega)
    have hPq : ladP (k+1) s = ladP k s * ((lad s (k+1) : ℚ) / ((lad s (k+1) : ℚ) + 1)) := by
      unfold ladP
      rw [Finset.prod_Icc_succ_top (show 2 ≤ k + 1 by omega)]
    have hPR : (ladP (k+1) s : ℝ) =
        (ladP k s : ℝ) * ((lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1)) := by
      rw [hPq]
      push_cast
      ring
    have hs := step (k+1) (by omega) hkM
    simp only [Nat.add_sub_cancel] at hs
    have hkey : (lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1) * q k ≤ q (k+1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hr : (0:ℝ) ≤ (lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1) := by positivity
    rw [hPR]
    calc (ladP k s : ℝ) * ((lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1)) / 3
        = ((ladP k s : ℝ) / 3) * ((lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1)) := by ring
      _ ≤ q k * ((lad s (k+1) : ℝ) / ((lad s (k+1) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ih' hr
      _ ≤ q (k+1) := by rw [mul_comm]; exact hkey

end Coalition
