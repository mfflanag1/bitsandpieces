import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L31: `y_K_one`

Group: forms. Difficulty guess: medium. Uses: `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Theorem 4.1: for `K = 1` the rule pays `w · b_i`.

**Proof hint.** With `K = 1`, `Fm φ x = dot w x` for `w = φ.w ⟨0,_⟩` (the image is a singleton; `Finset.inf'_singleton`). Then `capC = dot w (b i)` (`dot w (b i) ≤ dot w (agg b)`), and `Fm(b_S + b_i) - Fm(b_S) = dot w (b i)` (`dot_add`). So `rq q = (q + (1-q)) · dot w (b i) · Σ_S wt = dot w (b i)` on `[0,1]` (`wt_facts`). The integral over `[0, 1/j]` is `(1/j) dot w (b i)` (`intervalIntegral.integral_congr` on `uIcc`, `integral_const`). -/
theorem y_K_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (j : ℕ) (hj : 1 ≤ j) (hK : φ.K = 1) (i : ι) :
    yForms φ j b i = dot (φ.w ⟨0, φ.pos⟩) (b i) := by
  have hjpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hξ0 : (0:ℝ) < 1 / (j:ℝ) := by positivity
  have hξ1 : 1 / (j:ℝ) ≤ 1 := (div_le_one hjpos).2 (by exact_mod_cast hj)
  have hkw : ∀ k : Fin φ.K, φ.w k = φ.w ⟨0, φ.pos⟩ := fun k => by
    rw [show k = ⟨0, φ.pos⟩ from Fin.ext (show k.val = 0 by have := k.2; omega)]
  have hFm : ∀ x : Fin d → ℝ, Fm φ x = dot (φ.w ⟨0, φ.pos⟩) x := by
    intro x
    obtain ⟨w, hw, hFw⟩ := exists_F_eq φ.toTech x
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    show F φ.toTech x = _
    rw [hFw, hkw k]
  have hbi : ∀ e, b i e ≤ agg b e := fun e => by simpa using le_agg hb {i} e
  have hcapw : ∀ k : Fin φ.K, capC φ b k i = dot (φ.w ⟨0, φ.pos⟩) (b i) := by
    intro k
    unfold capC
    rw [hkw k]
    unfold Tg
    rw [hFm]
    exact min_eq_left (dot_mono (fun e => φ.nonneg _ e) hbi)
  have hterm : ∀ S : Finset ι, Fm φ (aggS b S + b i) - Fm φ (aggS b S) =
      dot (φ.w ⟨0, φ.pos⟩) (b i) := by
    intro S
    rw [hFm, hFm, dot_add]
    ring
  have hrq : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → rq φ b i q = dot (φ.w ⟨0, φ.pos⟩) (b i) := by
    intro q hq0 hq1
    have hW := (wt_facts (univ.erase i) q hq0 hq1).2
    unfold rq pq mq
    simp only [hcapw, hterm, ← Finset.sum_mul]
    rw [hW]
    ring
  have hint : ∫ q in (0:ℝ)..(1 / (j:ℝ)), rq φ b i q =
      ∫ _q in (0:ℝ)..(1 / (j:ℝ)), dot (φ.w ⟨0, φ.pos⟩) (b i) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le hξ0.le] at hq
    exact hrq q hq.1 (le_trans hq.2 hξ1)
  unfold yForms
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

end Withholding.Skel
