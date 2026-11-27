import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L54: `exists_sub_avg`

Group: leo. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Averaging: some `q`-subset of `s` has total at most `q/|s|` times the total of `s`.

**Proof hint.** Average over `s.powersetCard q`: each element lies in `C(|s|-1, q-1)` of the `C(|s|, q)` subsets, so `Σ_{t} Σ_{o∈t} f o = C(|s|-1,q-1) Σ_s f` (`Finset.sum_comm'`, `Finset.card_powersetCard`), and `C(|s|-1,q-1)/C(|s|,q) = q/|s|` (`Nat.succ_mul_choose_eq`). Then `Finset.exists_le_of_sum_le`. Alternatively induct on `|s|`, removing an element of maximal `f`. `q = 0`: take `∅`. -/
theorem exists_sub_avg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (q : ℕ)
    (hq : q ≤ s.card) (hs : 0 < s.card) :
    ∃ t ⊆ s, t.card = q ∧ ∑ o ∈ t, f o ≤ ((q : ℝ) / s.card) * ∑ o ∈ s, f o := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact ⟨∅, empty_subset _, rfl, by simp⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  have hq' : q' ≤ n := by omega
  have hcard : (s.powersetCard (q'+1)).card = (n+1).choose (q'+1) := by
    rw [card_powersetCard, hn]
  have h1 : ∀ t ∈ s.powersetCard (q'+1), ∑ o ∈ t, f o = ∑ o ∈ s, (if o ∈ t then f o else 0) := by
    intro t ht
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (mem_powersetCard.1 ht).1]
  have hc : ∀ o ∈ s, ((s.powersetCard (q'+1)).filter (fun t => o ∈ t)).card = n.choose q' := by
    intro o ho
    have h2 := card_filter_powersetCard_subset {o} s (q'+1) (singleton_subset_iff.2 ho)
      (by simp)
    have h3 : (s.powersetCard (q'+1)).filter (fun t => o ∈ t)
        = (s.powersetCard (q'+1)).filter (fun t => {o} ⊆ t) :=
      Finset.filter_congr (fun t _ => singleton_subset_iff.symm)
    rw [h3, h2, hn]
    simp
  have key : ∑ t ∈ s.powersetCard (q'+1), ∑ o ∈ t, f o = (n.choose q' : ℝ) * ∑ o ∈ s, f o := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o ho
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc o ho]
  have hid : ((n:ℝ)+1) * (n.choose q' : ℝ) = ((n+1).choose (q'+1) : ℝ) * ((q':ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n q'
  have hPne : (s.powersetCard (q'+1)).Nonempty := powersetCard_nonempty.2 (by omega)
  obtain ⟨t, ht, hle⟩ := Finset.exists_le_of_sum_le (f := fun t => ∑ o ∈ t, f o)
    (g := fun _ => (((q'+1 : ℕ) : ℝ) / (s.card : ℝ)) * ∑ o ∈ s, f o) hPne (by
      rw [Finset.sum_const, nsmul_eq_mul, key, hcard]
      have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
      have hEq : ((n+1).choose (q'+1) : ℝ) * ((((q'+1 : ℕ) : ℝ)) / ((s.card : ℕ) : ℝ))
          = (n.choose q' : ℝ) := by
        rw [hn]; push_cast
        field_simp
        linarith [hid]
      rw [← mul_assoc, hEq])
  exact ⟨t, (mem_powersetCard.1 ht).1, (mem_powersetCard.1 ht).2, hle⟩

end Withholding.Skel
