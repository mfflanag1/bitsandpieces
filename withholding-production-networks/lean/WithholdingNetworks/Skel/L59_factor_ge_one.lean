import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L59: `factor_ge_one`

Group: leo. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Table 2, rows with value `1`: every admissible rule on a Leontief institution has factor `≥ 1`.

**Proof hint.** At the profile `b ≡ 1`, `leoS b univ = m > 0` (each resource sums to `m`; `Finset.inf'_const`-style). Coverage of `N` and the factor give `m ≤ Σ y ≤ κ m`. -/
theorem factor_ge_one {k m : ℕ} [NeZero k] (hm : 0 < m)
    (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (κ : ℝ) (hy : AdmissibleS leoS y)
    (hf : FactorS leoS y κ) : 1 ≤ κ := by
  have hcnt : ∀ j : Fin k, ∑ o ∈ (univ : Finset (Fin k × Fin m)).filter (fun o => o.1 = j), (1 : ℝ)
      = (m : ℝ) := by
    intro j
    rw [Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ j) h)]
    simp
  have hleo : leoS (fun _ => (1 : ℝ)) (univ : Finset (Fin k × Fin m)) = m := by
    unfold leoS
    simp only [hcnt, Finset.inf'_const]
  have hcov := hy.cover (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (univ : Finset (Fin k × Fin m))
  have hf' := hf (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  rw [hleo] at hcov hf'
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 1 * (m : ℝ) ≤ κ * m := by linarith
  exact le_of_mul_le_mul_right h1 hmr

end Withholding.Skel
