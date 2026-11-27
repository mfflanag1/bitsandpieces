import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L07_F_le_cover
import CoalitionSize.Coalition.L20_embed_facts
import CoalitionSize.Coalition.L21_kappa_ge_one

/-!
# Coalition skeleton lemma L23: `bool_budget`

Group: bridge. Difficulty guess: medium. Uses: F_le_cover, embed_facts, kappa_ge_one.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L23_bool_budget.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The `budget` field of `FanoK3.Admissible` for the restriction of a rule with factor `κ`.

**Proof hint.** `w / k` is a fractional cover (cast `hw`, divide by `k > 0`), so by `F_le_cover` (aggregates `≥ 0`) `F (agg (embed P) univ) ≤ Σ_r (w_r/k) * cap_r` (`(embed_facts P).2.2` with `C = fun _ => true`; `univ.filter (fun _ => true = true) = univ` by `simp`). Combine with `h.budget`, `κ ≥ 0` (`kappa_ge_one`), multiply by `k`, `push_cast`. -/
theorem bool_budget {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ) (P : FanoK3.Profile)
    (w : Fin 7 → ℕ) (k : ℕ) (hk : 0 < k) (hw : ∀ l, k ≤ ∑ r, if FanoK3.onLine l r then w r else 0) :
    (k : ℝ) * ∑ i, y (embed P) i ≤ κ * ((∑ r, w r * FanoK3.cap P (fun _ => true) r : ℕ) : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hagg : ∀ r, agg (embed P) (univ : Finset (Fin 5)) r = (FanoK3.cap P (fun _ => true) r : ℝ) := by
    intro r
    have := (embed_facts P).2.2 (fun _ => true) r
    simpa using this
  -- w / k is a fractional cover
  have hcov : ∀ l, 1 ≤ ∑ r, if FanoK3.onLine l r then (w r : ℝ) / k else 0 := by
    intro l
    have hl : (k : ℝ) ≤ ∑ r, if FanoK3.onLine l r then (w r : ℝ) else 0 := by
      exact_mod_cast hw l
    have e : ∑ r, (if FanoK3.onLine l r then (w r : ℝ) / k else 0) =
        (∑ r, if FanoK3.onLine l r then (w r : ℝ) else 0) / k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp
    rw [e, le_div_iff₀ hkR]
    linarith
  have hF := F_le_cover (c := agg (embed P) univ)
    (fun r => by rw [hagg]; positivity) (fun r => by positivity) hcov
  simp only [hagg] at hF
  have hbud := h.budget (embed P) (embed_facts P).1
  have hκ : 0 ≤ κ := by linarith [kappa_ge_one h]
  have hkey : (k : ℝ) * ∑ r, ((w r : ℝ) / k) * (FanoK3.cap P (fun _ => true) r : ℝ) =
      ∑ r, (w r : ℝ) * (FanoK3.cap P (fun _ => true) r : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    field_simp
  push_cast
  calc (k : ℝ) * ∑ i, y (embed P) i ≤ k * (κ * F (agg (embed P) univ)) :=
        mul_le_mul_of_nonneg_left hbud hkR.le
    _ = κ * (k * F (agg (embed P) univ)) := by ring
    _ ≤ κ * (k * ∑ r, ((w r : ℝ) / k) * (FanoK3.cap P (fun _ => true) r : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hkR.le) hκ
    _ = κ * ∑ r, (w r : ℝ) * (FanoK3.cap P (fun _ => true) r : ℝ) := by rw [hkey]

end Coalition
