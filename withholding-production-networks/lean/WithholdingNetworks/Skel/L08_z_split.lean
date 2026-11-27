import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L08: `z_split`

Group: forms. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Splitting the expectation `z_i^q` according to the bit of owner `i`.

**Proof hint.** `univ = insert i (univ.erase i)` and `Finset.powerset_insert`: the powerset is the disjoint union of `(univ.erase i).powerset` and its image under `insert i` (`Finset.sum_union`, `Finset.sum_image` with `insert` injective on sets not containing `i`). Weights: for `S ⊆ univ.erase i`, `wt univ S q = q * wt (univ.erase i) S q` and `wt univ (insert i S) q = (1-q) * wt (univ.erase i) S q` (`card_erase_of_mem`, `card_insert_of_notMem`, `pow_succ`, careful with `ℕ` subtraction: `#univ - #S = (#univ - 1 - #S) + 1`). -/
theorem z_split {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) :
    zq φ b i q = ∑ S ∈ (univ.erase i).powerset, wt (univ.erase i) S q *
      (q * capC φ b (Wsel φ b S) i + (1 - q) * capC φ b (Wsel φ b (insert i S)) i) := by
  have hu : (univ : Finset ι) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  have hsplit := Finset.sum_powerset_insert (s := univ.erase i) (a := i)
    (notMem_erase i univ) (fun P => wt univ P q * capC φ b (Wsel φ b P) i)
  rw [← hu] at hsplit
  unfold zq
  rw [hsplit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
  have hsS : S.card ≤ (univ.erase i).card := card_le_card (mem_powerset.1 hS)
  have hcard : (univ.erase i).card + 1 = (univ : Finset ι).card := by
    rw [card_erase_of_mem (mem_univ i)]
    have := card_pos.2 ⟨i, mem_univ i⟩
    omega
  have hcI : (insert i S).card = S.card + 1 := card_insert_of_notMem hiS
  have w1 : wt univ S q = q * wt (univ.erase i) S q := by
    unfold wt
    rw [← hcard, show (univ.erase i).card + 1 - S.card = ((univ.erase i).card - S.card) + 1 by omega,
      pow_succ]
    ring
  have w2 : wt univ (insert i S) q = (1 - q) * wt (univ.erase i) S q := by
    unfold wt
    rw [hcI, ← hcard,
      show (univ.erase i).card + 1 - (S.card + 1) = (univ.erase i).card - S.card by omega,
      pow_succ]
    ring
  rw [w1, w2]
  ring

end Withholding.Skel
