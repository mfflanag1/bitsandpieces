/-
Lemma 1 of `efx2/results/POSITIVE_EFX_NONEMPTY_RATIO_REDUCTION.md`:
for strictly positive chores and `m > n-1` items, every bundle of a complete
chores-EFX allocation is nonempty.
-/
import ResultsEfx.TriValCert.Basic

namespace TriValCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/--
If some bundle is empty then every bundle holds at most one chore.

Against an empty bundle the EFX comparison reads `cost i (A i \ {g}) ≤ 0`, and
strict positivity forces the remainder `A i \ {g}` to be empty.
-/
lemma card_le_one_of_bundle_eq_empty {c : Fin n → ι → ℝ} (hc : ∀ i x, 0 < c i x)
    {A : ι → Fin n} (hA : IsEFX c A) {t : Fin n} (ht : bundle A t = ∅) (i : Fin n) :
    (bundle A i).card ≤ 1 := by
  by_contra hcard
  rw [Nat.not_le] at hcard
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < (bundle A i).card)
  have hrem : ((bundle A i).erase g).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hg]
    omega
  have hle := hA i t g hg
  rw [ht] at hle
  simp only [cost_empty] at hle
  exact absurd hle (not_le.2 (cost_pos hc i hrem))

/--
**Lemma 1 (nonempty bundles).**  With strictly positive singleton costs and at
least `n` chores, every bundle of a complete chores-EFX allocation among `n`
agents is nonempty.

The hypothesis `n ≤ Fintype.card ι` is the statement `m > n - 1` over `ℕ`.
-/
theorem bundle_nonempty {c : Fin n → ι → ℝ} (hc : ∀ i x, 0 < c i x)
    {A : ι → Fin n} (hA : IsEFX c A) (hm : n ≤ Fintype.card ι) (t : Fin n) :
    (bundle A t).Nonempty := by
  rcases Finset.eq_empty_or_nonempty (bundle A t) with hempty | hne
  · exfalso
    have hone : ∀ i, (bundle A i).card ≤ 1 :=
      card_le_one_of_bundle_eq_empty hc hA hempty
    have hsplit : ∑ s, (bundle A s).card
        = ∑ s ∈ Finset.univ.erase t, (bundle A s).card + (bundle A t).card :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ t)).symm
    have hbound : ∑ s ∈ Finset.univ.erase t, (bundle A s).card
        ≤ (Finset.univ.erase t).card * 1 :=
      Finset.sum_le_card_nsmul _ _ 1 fun s _ => hone s
    have hcardt : (bundle A t).card = 0 := by rw [hempty]; rfl
    have herase : (Finset.univ.erase t).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
        Fintype.card_fin]
    rw [herase] at hbound
    have hpos : 0 < n := t.pos
    have := sum_card_bundle A
    rw [hsplit, hcardt] at this
    omega
  · exact hne

/--
For three agents, the two bundles entering an EFX comparison miss at least one
chore, which lies in the third bundle.
-/
theorem card_two_bundles_le_card_sub_one {c : Fin 3 → ι → ℝ} (hc : ∀ i x, 0 < c i x)
    {A : ι → Fin 3} (hA : IsEFX c A) (hm : 3 ≤ Fintype.card ι) {i j : Fin 3}
    (hij : i ≠ j) :
    (bundle A i).card + (bundle A j).card + 1 ≤ Fintype.card ι := by
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    revert hij; revert i j; decide
  have hk : 1 ≤ (bundle A k).card :=
    Finset.card_pos.2 (bundle_nonempty hc hA (by simpa using hm) k)
  have := card_bundle_add_card_bundle_add_card_bundle_le (A := A) hij hik hjk
  omega

end TriValCert
