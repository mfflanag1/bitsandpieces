import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L104: `kappa_ge_one`

Group: wp. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Coverage of `N` and the factor force `κ ≥ 1`.

**Proof hint.** At `b ≡ 1` (in the domain), `leoS b univ = n0 > 0`; `hy.cover` with `univ` and `hy.budget` give `n0 ≤ Σ y ≤ κ n0`. -/
theorem kappa_ge_one {n n0 : ℕ} (hn0 : 1 ≤ n0) (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ)
    (hy : WPAdm y κ) : 1 ≤ κ := by
  have hcnt : ∀ j : Fin (n + 2), ∑ o ∈ (univ : Finset (WOwner n n0)).filter (fun o => o.1 = j), (1 : ℝ)
      = (n0 : ℝ) := by
    intro j
    rw [Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ j) h)]
    simp
  have hb : InUnit (fun _ : WOwner n n0 => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_refl _⟩
  have hleo : leoS (fun _ : WOwner n n0 => (1 : ℝ)) (univ : Finset (WOwner n n0)) = n0 := by
    unfold leoS
    simp only [hcnt, Finset.inf'_const]
  have hcov := hy.cover _ hb (univ : Finset (WOwner n n0))
  have hbud := hy.budget _ hb
  rw [hleo] at hcov hbud
  have hmr : (0 : ℝ) < n0 := by exact_mod_cast (by omega : 0 < n0)
  have h1 : 1 * (n0 : ℝ) ≤ κ * n0 := by linarith
  exact le_of_mul_le_mul_right h1 hmr

end Withholding.Skel
