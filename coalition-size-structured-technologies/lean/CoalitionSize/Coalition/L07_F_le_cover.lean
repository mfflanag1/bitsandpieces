import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L07: `F_le_cover`

Group: geom. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L07_F_le_cover.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Weak duality: a fractional line cover `w ≥ 0` bounds `F c ≤ Σ_r w_r c_r`.

**Proof hint.** `csSup_le` with nonemptiness from `x = 0` (feasible since `c ≥ 0`; `load 0 r = 0` by `simp [load]`). For feasible `x`: `Σ_l x_l ≤ Σ_l x_l * (Σ_r [r ∈ l] w_r)` (termwise, `x_l ≥ 0`, `hcov`), `= Σ_r w_r * load x r` (`Finset.mul_sum`, `Finset.sum_comm`, `ite_mul`/`mul_ite`), `≤ Σ_r w_r * c_r` (`mul_le_mul_of_nonneg_left`, `hw`). -/
theorem F_le_cover {c w : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) (hw : ∀ r, 0 ≤ w r)
    (hcov : ∀ l, 1 ≤ ∑ r, if FanoK3.onLine l r then w r else 0) : F c ≤ ∑ r, w r * c r := by
  have hne : ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible c x}).Nonempty :=
    ⟨∑ l, (0 : Fin 7 → ℝ) l, (0 : Fin 7 → ℝ), ⟨fun l => by simp, fun r => by simp [load, hc r]⟩, rfl⟩
  unfold F
  apply csSup_le hne
  rintro _ ⟨x, hx, rfl⟩
  have key : ∑ l, x l ≤ ∑ r, w r * load x r := by
    calc ∑ l, x l ≤ ∑ l, x l * (∑ r, if FanoK3.onLine l r then w r else 0) :=
          Finset.sum_le_sum (fun l _ => le_mul_of_one_le_right (hx.1 l) (hcov l))
      _ = ∑ r, w r * load x r := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          unfold load
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          split_ifs <;> ring
  exact key.trans (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hx.2 r) (hw r)))

end Coalition
