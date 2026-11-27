import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L22: `mix_le_rpow`

Group: forms. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The chord inequality of the tail bound: `q + (1-q) e^{-λu} ≤ (q + (1-q)e^{-λ})^u` for `u ∈ [0,1]` (paper l. 879–881, `log(q + (1-q)e^{-λu}) ≤ -α u`).

**Proof hint.** Concavity of `t ↦ t^u` on `[0,∞)` (`Real.concaveOn_rpow`) at the points `1` and `e^{-λ}` with weights `q, 1-q`: `q·1^u + (1-q)(e^{-λ})^u ≤ (q·1 + (1-q)e^{-λ})^u` (`ConcaveOn.2`). `(e^{-λ})^u = e^{-λu}` (`Real.exp_mul`, `Real.rpow_def_of_pos`/`Real.exp_one_rpow`), `1^u = 1` (`Real.one_rpow`). -/
theorem mix_le_rpow (q lam u : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hlam : 0 ≤ lam) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    q + (1 - q) * Real.exp (-lam * u) ≤ (q + (1 - q) * Real.exp (-lam)) ^ u := by
  have hc : q • (1 : ℝ) ^ u + (1 - q) • (Real.exp (-lam)) ^ u
      ≤ (q • (1 : ℝ) + (1 - q) • Real.exp (-lam)) ^ u :=
    (Real.concaveOn_rpow hu0 hu1).2 (Set.mem_Ici.2 zero_le_one)
      (Set.mem_Ici.2 (Real.exp_pos _).le) hq0 (by linarith) (by ring)
  have h1 : (Real.exp (-lam)) ^ u = Real.exp (-lam * u) := (Real.exp_mul _ _).symm
  simp only [smul_eq_mul, Real.one_rpow, mul_one, h1] at hc
  linarith

end Withholding.Skel
