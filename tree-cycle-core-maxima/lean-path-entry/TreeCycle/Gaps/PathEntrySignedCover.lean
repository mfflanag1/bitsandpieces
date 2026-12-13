import TreeCycle.Gaps.AssignmentDual

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Signed maximum assignment dual, reduced to the checked nonnegative
matrix theorem by adding a rowwise constant and relabeling the optimal
columns. Tightness is on each actual optimal arc. -/
theorem exists_signed_assignment_dual (A : J → J → ℝ) (π : Equiv.Perm J)
    (h : ∀ σ : Equiv.Perm J, (∑ i, A i (σ i)) ≤ ∑ i, A i (π i)) :
    ∃ l r : J → ℝ, (∀ i j, A i j ≤ l i + r j) ∧
      ∀ i, l i + r (π i) = A i (π i) := by
  let C : J → ℝ := fun i => ∑ j, |A i (π j)|
  let B : J → J → ℝ := fun i j => A i (π j) + C i
  have hC (i j : J) : |A i (π j)| ≤ C i :=
    Finset.single_le_sum (fun k _ => abs_nonneg (A i (π k))) (Finset.mem_univ j)
  have hB : ∀ i j, 0 ≤ B i j := by
    intro i j
    dsimp [B]
    linarith [hC i j, neg_abs_le (A i (π j))]
  have hd : TriMarket.Gaps.TreeCut.OptimalDiagonal B := by
    intro σ
    simp only [TriMarket.Gaps.TreeCut.edgeScore, B, Finset.sum_add_distrib]
    exact add_le_add_left (h (σ.trans π)) _
  obtain ⟨l, r, _, _, hcover, htight⟩ :=
    TriMarket.Gaps.TreeCut.AssignDual.exists_nonnegative_edge_dual B hB hd
  refine ⟨fun i => l i - C i, fun j => r (π.symm j), ?_, ?_⟩
  · intro i j
    have hc := hcover i (π.symm j)
    simp only [B, Equiv.apply_symm_apply] at hc
    linarith
  · intro i
    simp only [π.symm_apply_apply]
    have ht := htight i
    dsimp [B] at ht
    linarith

/-- Algebraic half of the signed layered-flow payoff proof: if an optimal
cycle cover has an unused return dummy e, summing the assignment potentials
at a vertex gives nonnegative player prices. Every team's rotation using e
is covered, and the player-only total is no more than the optimal cover.
No path-network or integrality assumption is needed for this projection. -/
theorem cycle_cover_dual_projection (A : J → J → ℝ) (π : Equiv.Perm J)
    (h : ∀ σ : Equiv.Perm J, (∑ i, A i (σ i)) ≤ ∑ i, A i (π i))
    (hloop : ∀ i, A i i = 0) (players : Finset J) (e : J)
    (_he : e ∉ players) (hπ : π e = e) :
    ∃ p : J → ℝ, (∀ i, 0 ≤ p i) ∧ p e = 0 ∧
      (∑ i ∈ players, p i) ≤ (∑ i, A i (π i)) ∧
      ∀ (S : Finset J) (σ : Equiv.Perm S), S ⊆ insert e players →
        (∑ i : S, A i (σ i)) ≤ ∑ i ∈ S.erase e, p i := by
  classical
  obtain ⟨l, r, hcover, htight⟩ := exists_signed_assignment_dual A π h
  let p : J → ℝ := fun i => l i + r i
  have hnn (i : J) : 0 ≤ p i := hloop i ▸ hcover i i
  have hz : p e = 0 := by simpa [p, hπ, hloop] using htight e
  refine ⟨p, hnn, hz, ?_, ?_⟩
  · calc
      (∑ i ∈ players, p i) ≤ ∑ i, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
      _ = ∑ i, A i (π i) := by
        conv_rhs => simp only [← htight]
        simp only [p, Finset.sum_add_distrib, Equiv.sum_comp π r]
  · intro S σ _
    let rS : S → ℝ := fun i => r i
    have hσ : (∑ i : S, r (σ i)) = ∑ i : S, r i := Equiv.sum_comp σ rS
    have hn : (∑ i : S, A i (σ i)) ≤ ∑ i : S, (l i + r (σ i)) :=
      Finset.sum_le_sum (fun i _ => hcover i (σ i))
    calc
      (∑ i : S, A i (σ i)) ≤ ∑ i : S, (l i + r (σ i)) := hn
      _ = ∑ i : S, p i := by simp only [p, Finset.sum_add_distrib, hσ]
      _ = ∑ i ∈ S, p i := Finset.sum_attach S p
      _ = ∑ i ∈ S.erase e, p i := by
        by_cases hs : e ∈ S
        · have hp := Finset.sum_erase_add S p hs
          rw [hz, add_zero] at hp
          exact hp.symm
        · rw [Finset.erase_eq_of_notMem hs]

private noncomputable def rowBound (A : J → J → ℝ) (i : J) : ℝ := ∑ j, |A i j|

noncomputable def masked (A : J → J → ℝ) (ok : J → J → Prop) [DecidableRel ok]
    (i j : J) : ℝ :=
  if ok i j then A i j else -1 - ∑ i', rowBound A i'

/-- The completing assignment has the same exact value as a
maximizing valid cycle cover. The penalty is chosen from the data and
works for arbitrary signed real edge scores. -/
theorem exists_optimal_valid_permutation (A : J → J → ℝ) (ok : J → J → Prop)
    [DecidableRel ok] (hloop : ∀ i, ok i i) (hdiag : ∀ i, A i i = 0) :
    ∃ π : Equiv.Perm J, (∀ i, ok i (π i)) ∧ ∀ σ : Equiv.Perm J,
      (∑ i, masked A ok i (σ i)) ≤ ∑ i, masked A ok i (π i) := by
  classical
  let f : Equiv.Perm J → ℝ := fun π => ∑ i, masked A ok i (π i)
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (Finset.univ_nonempty) f
  have hop (σ : Equiv.Perm J) : f σ ≤ f π := hπ ▸ Finset.le_sup' f (Finset.mem_univ σ)
  refine ⟨π, ?_, hop⟩
  intro i
  by_contra hbad
  have hr (j : J) : 0 ≤ rowBound A j := Finset.sum_nonneg (fun k _ => abs_nonneg (A j k))
  have hu : ∀ j k, masked A ok j k ≤ rowBound A j := by
    intro j k
    by_cases h : ok j k
    · exact (if_pos h).trans_le ((le_abs_self _).trans
        (Finset.single_le_sum (fun q _ => abs_nonneg (A j q)) (Finset.mem_univ k)))
    · rw [masked, if_neg h]
      linarith [Finset.sum_nonneg (fun j _ => hr j : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ rowBound A j), hr j]
  have hsum : f π = masked A ok i (π i) +
      ∑ j ∈ Finset.univ.erase i, masked A ok j (π j) := by
    dsimp [f]
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hbound := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hu j (π j))
  have hwhole := Finset.sum_erase_add Finset.univ (rowBound A) (Finset.mem_univ i)
  have h0 : f (Equiv.refl J) = 0 := by simp [f, masked, hloop, hdiag]
  have hnonneg : 0 ≤ f π := h0 ▸ hop (Equiv.refl J)
  rw [hsum, masked, if_neg hbad] at hnonneg
  linarith [hr i]

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.exists_optimal_valid_permutation

#print axioms TriMarket.Gaps.PathEntry.cycle_cover_dual_projection
