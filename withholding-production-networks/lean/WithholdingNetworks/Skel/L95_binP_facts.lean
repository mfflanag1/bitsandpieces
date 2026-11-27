import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP

/-!
# Lemma L95: `binP_facts`

Group: wp. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Binary profiles are in the domain, and their grand worth is the smallest count.

**Proof hint.** Domain: `split_ifs <;> norm_num`. Worth: resource `j` sums to `#{o | o < c j} = c j` (`Finset.sum_boole`, `c j ≤ n0`); then `Finset.inf'` of the casts. -/
theorem binP_facts {n n0 : ℕ} (c : Fin (n + 2) → ℕ) (hc : ∀ j, c j ≤ n0) :
    InUnit (binP (n0 := n0) c) ∧
      leoS (binP (n0 := n0) c) univ = univ.inf' univ_nonempty (fun j => (c j : ℝ)) := by
  have hcount : ∀ j : Fin (n + 2), ∑ b : Fin n0, binP (n0 := n0) c (j, b) = (c j : ℝ) := by
    intro j
    simp only [binP]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (hc j)]
  have hfib : ∀ j : Fin (n + 2),
      ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j), binP (n0 := n0) c o = (c j : ℝ) := by
    intro j
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [hcount j]
    · intro a _ ha
      simp [ha]
    · intro h
      exact absurd (mem_univ _) h
  refine ⟨?_, ?_⟩
  · intro o
    unfold binP
    split_ifs <;> norm_num
  · unfold leoS
    simp only [hfib]

end Withholding.Skel
