import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L06_le_F

/-!
# Coalition skeleton lemma L21: `kappa_ge_one`

Group: bridge. Difficulty guess: easy. Uses: le_F.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L21_kappa_ge_one.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- A covering rule with factor `κ` has `κ ≥ 1` (needed to scale fractional covers in `bool_budget`).

**Proof hint.** Take `b = fun _ _ => 1` (in the box). The aggregate is `5` on every resource; `x = fun _ => 1` is feasible (`load x r = 3 ≤ 5`, `simp [load, Fin.sum_univ_seven, FanoK3.onLine]`), so `7 ≤ F (agg b univ)` by `le_F`. From `h.cover b _ univ` and `h.budget b _`: `F ≤ κ * F` with `F > 0`, hence `1 ≤ κ` (`le_of_mul_le_mul_right` or `nlinarith`). -/
theorem kappa_ge_one {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ) : 1 ≤ κ := by
  have hb : InBox (fun (_ : Fin 5) (_ : Fin 7) => (1 : ℝ)) := fun _ _ => ⟨zero_le_one, le_refl _⟩
  have hfeas : Feasible (agg (fun (_ : Fin 5) (_ : Fin 7) => (1 : ℝ)) univ) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, fun r => ?_⟩
    have hL : load (fun _ => (1 : ℝ)) r = 3 := by
      have hcard : ∀ r : Fin 7, (Finset.univ.filter (fun l : Fin 7 => FanoK3.onLine l r = true)).card = 3 := by
        decide
      unfold load
      rw [show (∑ l, if FanoK3.onLine l r then (fun _ => (1 : ℝ)) l else 0) =
          ∑ l, if FanoK3.onLine l r = true then (1 : ℝ) else 0 from rfl, Finset.sum_boole, hcard r]
      norm_num
    have hA : agg (fun (_ : Fin 5) (_ : Fin 7) => (1 : ℝ)) univ r = 5 := by
      simp [agg]
    rw [hL, hA]
    norm_num
  have h7 : (7 : ℝ) ≤ F (agg (fun (_ : Fin 5) (_ : Fin 7) => (1 : ℝ)) univ) := by
    have := le_F hfeas
    norm_num at this
    linarith
  have hcov := h.cover _ hb univ
  have hbud := h.budget _ hb
  have hF0 : (0 : ℝ) < F (agg (fun (_ : Fin 5) (_ : Fin 7) => (1 : ℝ)) univ) := by linarith
  exact le_of_mul_le_mul_right (by linarith) hF0

end Coalition
