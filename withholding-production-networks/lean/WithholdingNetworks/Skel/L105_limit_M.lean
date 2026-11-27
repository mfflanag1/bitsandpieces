import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L105: `limit_M`

Group: wp. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal Filter Topology

/-- Letting the abundant resources grow (`M → ∞`, paper l. 1631–1690) in the chain inequality.

**Proof hint.** Both sides are finite sums of rational functions of `M`; as `M → ∞` (`Filter.atTop` on `ℕ`, cast), `(M - s + t)/(M - s) → 1`, `κt/(M-s+t) → 0`, `M/(M - (N+s)) → 1` (`tendsto_natCast_atTop_atTop`, `Tendsto.div`, `tendsto_const_div_atTop_nhds_zero_nat`, `tendsto_finset_sum`). Conclude with `le_of_tendsto_of_tendsto'` (eventually version: `Filter.eventually_atTop`). `N + t ≥ 1` for `t ≥ 1`. -/
theorem limit_M (N s : ℕ) (D κ : ℝ)
    (h : ∀ M : ℕ, 2 * s + N + 1 ≤ M →
      (s : ℝ) - ∑ t ∈ Icc 1 s, (D * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s)) +
          κ * t / ((M : ℝ) - s + t)) ≤
        D * (N + s) * M / ((M : ℝ) - (N + s))) :
    (s : ℝ) - D * ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t) ≤ D * (N + s) := by
  have hM : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun M : ℕ => (M : ℝ) - s) atTop atTop :=
    Tendsto.congr (f₁ := fun M : ℕ => (M : ℝ) + -(s : ℝ)) (fun M => by ring)
      (tendsto_atTop_add_const_right _ (-(s : ℝ)) hM)
  have hc : Tendsto (fun M : ℕ => (M : ℝ) - ((N : ℝ) + s)) atTop atTop :=
    Tendsto.congr (f₁ := fun M : ℕ => (M : ℝ) + -((N : ℝ) + s)) (fun M => by ring)
      (tendsto_atTop_add_const_right _ (-((N : ℝ) + s)) hM)
  have hterm : ∀ t : ℕ, 1 ≤ t → Tendsto (fun M : ℕ => D * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s))
      + κ * t / ((M : ℝ) - s + t)) atTop (𝓝 (D * ((t : ℝ) / (N + t)) * (1 + 0) + 0)) := by
    intro t ht1
    have hr' : Tendsto (fun M : ℕ => (M : ℝ) - s + t) atTop atTop :=
      tendsto_atTop_add_const_right _ (t : ℝ) hr
    have e1 : Tendsto (fun M : ℕ => (t : ℝ) / ((M : ℝ) - s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr
    have e2 : Tendsto (fun M : ℕ => κ * t / ((M : ℝ) - s + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr'
    have e3 : Tendsto (fun M : ℕ => D * ((t : ℝ) / (N + t)) * (1 + (t : ℝ) / ((M : ℝ) - s)))
        atTop (𝓝 (D * ((t : ℝ) / (N + t)) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add e1)
    refine Tendsto.congr' ?_ (e3.add e2)
    filter_upwards [eventually_ge_atTop (2 * s + N + 1)] with M hMM
    have hMr : (2 * s + N + 1 : ℝ) ≤ M := by exact_mod_cast hMM
    have hpos : (0 : ℝ) < (M : ℝ) - s := by
      have : (0 : ℝ) ≤ s := by positivity
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    have hNt : (N : ℝ) + t ≠ 0 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have : (0 : ℝ) ≤ N := by positivity
      intro h0
      linarith
    have hpos' : (M : ℝ) - s ≠ 0 := hpos.ne'
    have hpos2 : (M : ℝ) - s + t ≠ 0 := by
      have : (0 : ℝ) ≤ t := by positivity
      intro h0
      linarith
    field_simp
  have hG : Tendsto (fun M : ℕ => D * (N + s) * M / ((M : ℝ) - (N + s))) atTop
      (𝓝 (D * (N + s) * (1 + 0))) := by
    have e1 : Tendsto (fun M : ℕ => ((N : ℝ) + s) / ((M : ℝ) - (N + s))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc
    refine Tendsto.congr' ?_ (tendsto_const_nhds.mul (tendsto_const_nhds.add e1))
    filter_upwards [eventually_ge_atTop (2 * s + N + 1)] with M hMM
    have hMr : (2 * s + N + 1 : ℝ) ≤ M := by exact_mod_cast hMM
    have hpos : (0 : ℝ) < (M : ℝ) - (N + s) := by
      have : (0 : ℝ) ≤ s := by positivity
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    have hpos' : (M : ℝ) - (N + s) ≠ 0 := hpos.ne'
    field_simp
    ring
  have hF := tendsto_const_nhds (x := (s : ℝ)) |>.sub
    (tendsto_finsetSum (Icc 1 s) (fun t ht => hterm t (mem_Icc.1 ht).1))
  have hev : (fun M : ℕ => (s : ℝ) - ∑ t ∈ Icc 1 s, (D * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s)) +
          κ * t / ((M : ℝ) - s + t))) ≤ᶠ[atTop]
      (fun M : ℕ => D * (N + s) * M / ((M : ℝ) - (N + s))) :=
    Filter.eventually_atTop.2 ⟨2 * s + N + 1, fun M hMM => h M hMM⟩
  have key := le_of_tendsto_of_tendsto hF hG hev
  have hsumD : ∑ t ∈ Icc 1 s, D * ((t : ℝ) / (N + t)) = D * ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t) := by
    rw [Finset.mul_sum]
  simp only [add_zero, mul_one] at key
  linarith [key, hsumD]

end Withholding.Skel
