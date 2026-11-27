import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L96_budget_bin

/-!
# Lemma L101: `extra_cap`

Group: wp. Difficulty guess: easy. Uses: `budget_bin` (L96_budget_bin).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The payments for the abundant resources vanish as `M → ∞` (paper l. 1648–1653): `Σ_{j≥2} π_j ≤ κB/M`.

**Proof hint.** `budget_bin` at `cvec A B M` (smallest count `B`): `Σ_{j≥2} tot_j ≤ Σ_j tot_j ≤ κ B` (`tot ≥ 0`, `Finset.sum_le_sum_of_subset_of_nonneg`); divide by `M` (`Finset.sum_div`). -/
theorem extra_cap {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (A B M : ℕ) (hBA : B ≤ A) (hBM : B ≤ M) (hA : A ≤ n0) (hM : M ≤ n0) (hM0 : 0 < M) :
    ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val), tot y (cvec A B M) j / M ≤ κ * B / M := by
  have hcinf : univ.inf' univ_nonempty (fun j : Fin (n + 2) => ((cvec (n := n) A B M j : ℕ) : ℝ)) = B := by
    apply le_antisymm
    · have := Finset.inf'_le (fun j : Fin (n + 2) => ((cvec (n := n) A B M j : ℕ) : ℝ))
        (mem_univ (1 : Fin (n + 2)))
      have h1 : cvec (n := n) A B M 1 = B := by
        unfold cvec; simp
      simp only [h1] at this
      exact_mod_cast this
    · apply Finset.le_inf'
      intro j _
      unfold cvec
      split_ifs <;> simp [hBA, hBM]
  have hbud := budget_bin y κ hy (cvec A B M) (fun j => by unfold cvec; split_ifs <;> omega)
  rw [hcinf] at hbud
  have hIn : ∀ c : Fin (n + 2) → ℕ, InUnit (binP (n := n) (n0 := n0) c) := fun c o => by
    unfold binP
    constructor <;> split_ifs <;> norm_num
  have hnn : ∀ j, 0 ≤ tot y (cvec A B M) j := fun j => by
    unfold tot
    exact Finset.sum_nonneg (fun o _ => hy.nonneg _ (hIn _) _)
  have hsub : ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val), tot y (cvec A B M) j
      ≤ ∑ j, tot y (cvec A B M) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hnn j)
  rw [← Finset.sum_div]
  have hM' : (0 : ℝ) ≤ M := by positivity
  gcongr
  linarith

end Withholding.Skel
