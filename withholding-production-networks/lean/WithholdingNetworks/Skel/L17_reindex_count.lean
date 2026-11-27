import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L17: `reindex_count`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Combinatorial reindexing: each `S` is counted once for every `i ∉ S`.

**Proof hint.** `S ∈ (univ.erase i).powerset ↔ i ∉ S` (`mem_powerset`, `subset_erase_iff`/`Finset.subset_univ`). Write the left side as `Σ_i Σ_{S ⊆ univ} [i ∉ S] f S` (`sum_filter`), swap (`sum_comm`), and count `#{i | i ∉ S} = card ι - #S` (`filter_not`, `card_compl`/`card_sdiff`). -/
theorem reindex_count {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) :
    ∑ i, ∑ S ∈ (univ.erase i).powerset, f S =
      ∑ P ∈ (univ : Finset ι).powerset, ((Fintype.card ι - P.card : ℕ) : ℝ) * f P := by
  have hfilt : ∀ i : ι, (univ.erase i).powerset
      = (univ : Finset ι).powerset.filter (fun S => i ∉ S) := by
    intro i
    ext S
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro h
      exact ⟨subset_univ _, fun hi => (mem_erase.1 (h hi)).1 rfl⟩
    · intro h x hx
      exact mem_erase.2 ⟨fun e => h.2 (e ▸ hx), mem_univ _⟩
  have hcomp : ∀ P : Finset ι, (univ.filter (fun i => i ∉ P)).card = Fintype.card ι - P.card := by
    intro P
    rw [show (univ.filter (fun i => i ∉ P)) = Pᶜ from by ext; simp, card_compl]
  have h1 : ∀ i : ι, ∑ S ∈ (univ.erase i).powerset, f S
      = ∑ P ∈ (univ : Finset ι).powerset, if i ∉ P then f P else 0 := by
    intro i
    rw [hfilt i, Finset.sum_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, hcomp P]

end Withholding.Skel
