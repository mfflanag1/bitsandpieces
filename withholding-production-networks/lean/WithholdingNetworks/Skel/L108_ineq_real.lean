import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L108: `ineq_real`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Extension from positive rationals to positive reals by continuity.

**Proof hint.** `φ x = (1-D)x + D log(1+x) - D(1+x)` is continuous on `(0,∞)` (`Real.continuousOn_log` composed with `1 + x > 0`). For `x > 0` take rationals `p_u/q_u → x` (e.g. `⌈x u⌉/u`; `tendsto_nat_ceil_div_atTop` style or `Rat.denseRange_cast` with `Dense.closure_eq`) and `le_of_tendsto` with `ContinuousAt.tendsto`. -/
theorem ineq_real (D : ℝ)
    (h : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      (1 - D) * ((p : ℝ) / q) + D * Real.log (1 + (p : ℝ) / q) ≤ D * (1 + (p : ℝ) / q))
    (x : ℝ) (hx : 0 < x) : (1 - D) * x + D * Real.log (1 + x) ≤ D * (1 + x) := by
  -- approximating rationals p_u / u with p_u = ⌈x u⌉₊
  have hpq : ∀ u : ℕ, 1 ≤ u →
      (1 - D) * (((⌈x * (u : ℝ)⌉₊ : ℕ) : ℝ) / (u : ℝ))
        + D * Real.log (1 + ((⌈x * (u : ℝ)⌉₊ : ℕ) : ℝ) / (u : ℝ))
        - D * (1 + ((⌈x * (u : ℝ)⌉₊ : ℕ) : ℝ) / (u : ℝ)) ≤ 0 := by
    intro u hu
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hup : (0 : ℝ) < u := by linarith
    have hceil : 1 ≤ ⌈x * (u : ℝ)⌉₊ := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      nlinarith
    have := h ⌈x * (u : ℝ)⌉₊ u hceil hu
    linarith
  have hPt : Filter.Tendsto (fun u : ℕ => ((⌈x * (u : ℝ)⌉₊ : ℕ) : ℝ) / (u : ℝ))
      Filter.atTop (nhds x) := by
    have hinv : Filter.Tendsto (fun u : ℕ => (1 : ℝ) / (u : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hup : Filter.Tendsto (fun u : ℕ => x + 1 / (u : ℝ)) Filter.atTop (nhds x) := by
      have := (tendsto_const_nhds (x := x)).add hinv
      rwa [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine Filter.eventually_atTop.2 ⟨1, fun u hu => ?_⟩
      have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have hup' : (0 : ℝ) < u := by linarith
      rw [le_div_iff₀ hup']
      exact Nat.le_ceil _
    · refine Filter.eventually_atTop.2 ⟨1, fun u hu => ?_⟩
      have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have hup' : (0 : ℝ) < u := by linarith
      rw [div_le_iff₀ hup']
      have hc : ((⌈x * (u : ℝ)⌉₊ : ℕ) : ℝ) < x * u + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have e : (x + 1 / (u : ℝ)) * u = x * u + 1 := by field_simp
      rw [e]
      exact hc.le
  have hφc : ContinuousAt (fun y : ℝ => (1 - D) * y + D * Real.log (1 + y) - D * (1 + y)) x := by
    have h1 : ContinuousAt (fun y : ℝ => 1 + y) x := continuousAt_const.add continuousAt_id
    have h2 : ContinuousAt (fun y : ℝ => Real.log (1 + y)) x := h1.log (by linarith)
    exact (((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul h2)).sub
      (continuousAt_const.mul h1))
  have hlim := hφc.tendsto.comp hPt
  have key := le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun u hu => hpq u hu⟩)
  linarith

end Withholding.Skel
