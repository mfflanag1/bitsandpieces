import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L16: `reindex_insert`

Group: forms. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Combinatorial reindexing `(i, S) ↦ (insert i S, i)` for `S ⊆ univ \ {i}`.

**Proof hint.** Rewrite the right side as `Σ_P Σ_{i∈P} c(|P|-1) f P` (`sum_const`, `card` as `Σ_{i∈P} 1`), swap to `Σ_i Σ_{P ∋ i}` (`Finset.sum_comm'` or `sum_comm` with filters), and biject `P ↦ P.erase i` with `(univ.erase i).powerset` (`Finset.sum_nbij'` with `insert`/`erase`, `insert_erase`, `erase_insert`, `card_insert_of_notMem`). -/
theorem reindex_insert {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (c : ℕ → ℝ) :
    ∑ i, ∑ S ∈ (univ.erase i).powerset, c S.card * f (insert i S) =
      ∑ P ∈ (univ : Finset ι).powerset, (P.card : ℝ) * c (P.card - 1) * f P := by
  have h1 : ∀ i : ι, ∑ S ∈ (univ.erase i).powerset, c S.card * f (insert i S)
      = ∑ P ∈ ((univ : Finset ι).powerset).filter (fun P => i ∈ P), c (P.card - 1) * f P := by
    intro i
    refine sum_nbij' (fun S => insert i S) (fun P => P.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact mem_filter.2 ⟨mem_powerset.2 (subset_univ _), mem_insert_self _ _⟩
    · intro P _
      exact mem_powerset.2 (erase_subset_erase i (subset_univ _))
    · intro S hS
      exact erase_insert (fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl)
    · intro P hP
      exact insert_erase (mem_filter.1 hP).2
    · intro S hS
      have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
      show c S.card * f (insert i S) = c ((insert i S).card - 1) * f (insert i S)
      rw [card_insert_of_notMem hiS, Nat.add_sub_cancel]
  simp only [h1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

end Withholding.Skel
