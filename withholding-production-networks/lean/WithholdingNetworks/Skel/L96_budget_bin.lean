import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L95_binP_facts

/-!
# Lemma L96: `budget_bin`

Group: wp. Difficulty guess: easy. Uses: `binP_facts` (L95_binP_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Budget at a binary profile: `Σ_j c_j π_j ≤ κ min_j c_j` (non-reporting owners' payments dropped).

**Proof hint.** `Σ_j tot_j ≤ Σ_o y (binP c) o` (`Fintype.sum_prod_type`, `sum_le_sum_of_subset_of_nonneg`, `hy.nonneg`) `≤ κ leoS = κ min_j c_j` (`hy.budget`, `binP_facts`). -/
theorem budget_bin {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (c : Fin (n + 2) → ℕ) (hc : ∀ j, c j ≤ n0) :
    ∑ j, tot y c j ≤ κ * univ.inf' univ_nonempty (fun j => (c j : ℝ)) := by
  have hU : InUnit (binP (n0 := n0) c) := (binP_facts c hc).1
  have hbud := hy.budget _ hU
  rw [(binP_facts c hc).2] at hbud
  calc ∑ j, tot y c j ≤ ∑ j, ∑ b : Fin n0, y (binP c) (j, b) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold tot
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun b _ _ => hy.nonneg _ hU _)
    _ = ∑ o, y (binP c) o := (Fintype.sum_prod_type (fun o => y (binP c) o)).symm
    _ ≤ κ * univ.inf' univ_nonempty (fun j => (c j : ℝ)) := hbud

end Withholding.Skel
