import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Basic

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
variable {ι : Type*} [Fintype ι]

/-- Appendix Step 3. Index rows by the old matching, labeling the unused row
  by the entrant. A partial assignment is the restriction of a permutation
  to its occupied columns. Every completion can keep the entrant's pair. -/
theorem complete_assignment (g : ι → ι → ℝ) (e : ι) (h : ℝ)
    (hdom : ∀ c d, d ≠ e → g c d ≤ g d d)
    (hdiag : ∀ d, d ≠ e → h ≤ g d d)
    (hfree : ∀ d, d ≠ e → h ≤ g e d)
    (Q : Finset ι) (σ : Equiv.Perm ι) (he : e ∈ Q) :
    ∃ τ : Equiv.Perm ι, τ e = σ e ∧
      (∑ d ∈ Q, (g (σ d) d - h)) ≤ ∑ d : ι, (g (τ d) d - h) := by
  classical
  let n := Fintype.card ι
  let p := fun (S : Finset ι) (π : Equiv.Perm ι) =>
    2 * n - S.card - (S.filter fun d => π d = d).card
  suffices aux : ∀ k S π, p S π = k → e ∈ S →
      ∃ τ : Equiv.Perm ι, τ e = π e ∧
        (∑ d ∈ S, (g (π d) d - h)) ≤ ∑ d : ι, (g (τ d) d - h) from
    aux _ Q σ rfl he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S π hk hes
    by_cases hs : S = Finset.univ
    · subst S
      exact ⟨π, rfl, le_rfl⟩
    have hlt : S.card < n := by
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hs⟩)
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (t := (Finset.univ : Finset ι)) hlt
    have hbe : b ≠ e := fun eq => hb (eq ▸ hes)
    have recur (U : Finset ι) (ρ : Equiv.Perm ι)
      (hu : e ∈ U) (hr : ρ e = π e) (hd : p U ρ < p S π)
      (hw : (∑ d ∈ S, (g (π d) d - h)) ≤ ∑ d ∈ U, (g (ρ d) d - h)) :
      ∃ τ : Equiv.Perm ι, τ e = π e ∧
        (∑ d ∈ S, (g (π d) d - h)) ≤ ∑ d : ι, (g (τ d) d - h) := by
        obtain ⟨τ, hτ, hbest⟩ := ih (p U ρ) (hk ▸ hd) U ρ rfl hu
        exact ⟨τ, hτ.trans hr, hw.trans hbest⟩
    by_cases hrow : π b = e
    · apply recur (insert b S) π (Finset.mem_insert_of_mem hes) rfl
      · have h1 := Finset.card_insert_of_notMem hb
        have h2 := Finset.card_le_card (s := S.filter fun d => π d = d)
          (t := (insert b S).filter fun d => π d = d) (by
             intro d hd
             simp only [Finset.mem_filter] at hd ⊢
             exact ⟨Finset.mem_insert_of_mem hd.1, hd.2⟩)
        have h3 := Finset.card_filter_le S (fun d => π d = d)
        change 2 * n - (insert b S).card - _ < 2 * n - S.card - _
        omega
      · rw [Finset.sum_insert hb, hrow]
        linarith [hfree b hbe]
    · let c := π b
      let ρ : Equiv.Perm ι := (Equiv.swap c b).trans π
      have hce : c ≠ e := hrow
      have hrfix : ∀ d, d ≠ c → d ≠ b → ρ d = π d := by
        intro d hc' hb'
        change π (Equiv.swap c b d) = π d
        rw [Equiv.swap_apply_of_ne_of_ne hc' hb']
      have hrc : ρ c = c := by
        change π (Equiv.swap c b c) = c
        rw [Equiv.swap_apply_left]
      have hre := hrfix e (Ne.symm hce) (Ne.symm hbe)
      have hweight : (∑ d ∈ S, (g (π d) d - h)) ≤
          ∑ d ∈ S, (g (ρ d) d - h) := by
        apply Finset.sum_le_sum
        intro d hd
        by_cases hdc : d = c
        · subst d
          rw [hrc]
          exact sub_le_sub_right (hdom _ _ hce) _
        · rw [hrfix d hdc (fun eq => hb (eq ▸ hd))]
      have hsub : (S.filter fun d => π d = d) ⊆ (S.filter fun d => ρ d = d) := by
        intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        refine ⟨hd.1, ?_⟩
        by_cases hdc : d = c
        · simpa [hdc] using hrc
        · rw [hrfix d hdc (fun eq => hb (eq ▸ hd.1)), hd.2]
      by_cases hcs : c ∈ S
      · have hstrict : (S.filter fun d => π d = d) ⊂ (S.filter fun d => ρ d = d) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, fun eq => ?_⟩
          have hm : c ∈ S.filter (fun d => ρ d = d) := Finset.mem_filter.mpr ⟨hcs, hrc⟩
          have hcdiag := (Finset.mem_filter.mp (eq.symm ▸ hm : c ∈ S.filter fun d => π d = d)).2
          have hcb : c = b := π.injective (show π c = π b from hcdiag)
          exact hb (hcb ▸ hcs)
        apply recur S ρ hes hre _ hweight
        have h1 := Finset.card_lt_card hstrict
        have h2 := Finset.card_filter_le S (fun d => π d = d)
        change 2 * n - S.card - _ < 2 * n - S.card - _
        omega
      · apply recur (insert c S) ρ (Finset.mem_insert_of_mem hes) hre
        · have h1 := Finset.card_insert_of_notMem hcs
          have h2 := Finset.card_le_card (hsub.trans (show
            (S.filter fun d => ρ d = d) ⊆ ((insert c S).filter fun d => ρ d = d) by
              intro d hd
              simp only [Finset.mem_filter] at hd ⊢
              exact ⟨Finset.mem_insert_of_mem hd.1, hd.2⟩))
          have h3 := Finset.card_filter_le S (fun d => π d = d)
          change 2 * n - (insert c S).card - _ < 2 * n - S.card - _
          omega
        · rw [Finset.sum_insert hcs, hrc]
          linarith [hdiag c hce]
/-- Exact unshifted completion inequality, with one increment for every
previously unused column. -/
theorem completion_gain (g : ι → ι → ℝ) (e : ι) (h : ℝ)
    (hdom : ∀ c d, d ≠ e → g c d ≤ g d d)
    (hdiag : ∀ d, d ≠ e → h ≤ g d d)
    (hfree : ∀ d, d ≠ e → h ≤ g e d)
    (Q : Finset ι) (σ : Equiv.Perm ι) (he : e ∈ Q) :
    ∃ τ : Equiv.Perm ι, τ e = σ e ∧
      (∑ d ∈ Q, g (σ d) d) + ((Fintype.card ι : ℝ) - Q.card) * h ≤
        ∑ d : ι, g (τ d) d := by
  obtain ⟨τ, hut, hw⟩ := complete_assignment g e h hdom hdiag hfree Q σ he
  refine ⟨τ, hut, ?_⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hw
  linarith

/-- Appendix Step 4's deficient entrant-containing case. The gain of
completion covers any loss from the one leftover prefix, provided that loss
is at most the minimum gain for one pair. -/
theorem completion_pays_prefix_loss (g : ι → ι → ℝ) (e : ι) (h cost : ℝ)
    (hdom : ∀ c d, d ≠ e → g c d ≤ g d d)
    (hdiag : ∀ d, d ≠ e → h ≤ g d d)
    (hfree : ∀ d, d ≠ e → h ≤ g e d)
    (hh : 0 ≤ h) (hloss : cost ≤ h)
    (Q : Finset ι) (σ : Equiv.Perm ι) (he : e ∈ Q) (hQ : Q.card < Fintype.card ι) :
    ∃ τ : Equiv.Perm ι, τ e = σ e ∧
      (∑ d ∈ Q, g (σ d) d) ≤ (∑ d : ι, g (τ d) d) - cost := by
  obtain ⟨τ, hut, hw⟩ := completion_gain g e h hdom hdiag hfree Q σ he
  have hcard : (Q.card : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hQ
  have gain : h ≤ ((Fintype.card ι : ℝ) - Q.card) * h := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ _ by linarith) hh
  exact ⟨τ, hut, by linarith⟩

end TriMarket.Gaps.PathEntry

#print axioms TriMarket.Gaps.PathEntry.completion_pays_prefix_loss

