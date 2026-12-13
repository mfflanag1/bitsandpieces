import TreeCycle.Gaps.PathEntrySegments
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators
set_option linter.unusedSectionVars false
namespace TriMarket.Gaps.PathEntry
open Finset
variable {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ} (L : Layered U n)

abbrev LayerTeam := {t : Fin n → U // ∀ i, L.layer (t i) = i.val + 1}

def teamNode (e : U) (t : LayerTeam L) : Fin (n + 1) → U := Fin.cases e t.val

theorem teamNode_layer (e : U) (he : L.layer e = 0) (t : LayerTeam L) (i : Fin (n + 1)) :
    L.layer (teamNode L e t i) = i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [teamNode] using he
  · simpa [teamNode] using t.property j

def teamCycleWeight (A : U → U → ℝ) (e : U) (t : LayerTeam L) : ℝ :=
  ∑ i : Fin (n + 1), A (teamNode L e t i) (teamNode L e t (finRotate (n + 1) i))

def LayerMatching (P : Finset (LayerTeam L)) : Prop :=
  ∀ t ∈ P, ∀ u ∈ P, t ≠ u → ∀ i, t.val i ≠ u.val i

theorem next_rotate (i : Fin (n + 1)) : (finRotate (n + 1) i).val = next (n := n) i.val := by
  by_cases hi : i.val < n
  · have eq := finRotate_of_lt hi
    rw [show i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ from rfl, eq]
    simp [next, Nat.ne_of_lt hi]
  · have hit : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    rw [hit, finRotate_last]
    simp [next]

theorem teamCycle_valid (e : U) (he : L.layer e = 0) (t : LayerTeam L)
    (i : Fin (n + 1)) :
    L.valid (teamNode L e t i) (teamNode L e t (finRotate (n + 1) i)) := by
  right
  rw [teamNode_layer L e he t, teamNode_layer L e he t, next_rotate]

open Function in
noncomputable def segmentTeam (π : Equiv.Perm U) (hv : ∀ u, L.valid u (π u))
    (u : layerFiber L π 0) : LayerTeam L :=
  ⟨fun j => ((movedPerm π)^[j.val+1] u.val).val,
    fun j => forward_layer L π hv u.val u.property _ (by have := j.isLt; omega)⟩

open Function in
theorem segmentTeam_inj_at (π : Equiv.Perm U) (hv : ∀ u, L.valid u (π u))
    (u v : layerFiber L π 0) (i : Fin n)
    (h : (segmentTeam L π hv u).val i = (segmentTeam L π hv v).val i) : u = v := by
  apply Subtype.ext
  have hi := (movedPerm π).injective.iterate (i.val+1)
  exact hi (Subtype.ext h)

def dummyInvariant (A : U → U → ℝ) : Prop :=
  (∀ u v, L.layer u = 0 → A u v = 0) ∧
  (∀ u v v', L.layer v = 0 → L.layer v' = 0 → A u v = A u v')

open Function in
theorem segment_weight (A : U → U → ℝ) (hA : dummyInvariant L A)
    (π : Equiv.Perm U) (hv : ∀ u, L.valid u (π u)) (e : U) (he : L.layer e = 0)
    (u : layerFiber L π 0) :
    (∑ i : Fin (n+1),
      let x := (moved_segments L π hv (u,i)).val
      A x (π x)) = teamCycleWeight L A e (segmentTeam L π hv u) := by
  unfold teamCycleWeight
  apply Finset.sum_congr rfl
  intro i _
  let x := ((movedPerm π)^[i.val] u.val).val
  have hx : L.layer x = i.val := forward_layer L π hv u.val u.property _ (Nat.le_of_lt_succ i.isLt)
  change A x (π x) = _
  by_cases hi0 : i.val = 0
  · rw [hA.1 x _ (hx.trans hi0), hA.1 _ _ ((teamNode_layer L e he _ _).trans hi0)]
  · have hnode : teamNode L e (segmentTeam L π hv u) i = x := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero
        (show i ≠ 0 from fun hi => hi0 (congrArg Fin.val hi))
      rfl
    rw [hnode]
    have hnx : L.layer (π x) = (finRotate (n+1) i).val := by
      rw [next_rotate, ← hx]
      exact moved_next L π hv ((movedPerm π)^[i.val] u.val)
    by_cases hilast : i.val = n
    · have hn0 : (finRotate (n+1) i).val = 0 := by rw [next_rotate, hilast]; simp [next]
      exact hA.2 x _ _ (hnx.trans hn0) ((teamNode_layer L e he _ _).trans hn0)
    · have hi' : i.val < n := by have := i.isLt; omega
      have hn : finRotate (n+1) i = (⟨i.val,hi'⟩ : Fin n).succ := finRotate_of_lt hi'
      rw [hn]
      congr 1
      change π x = ((movedPerm π)^[i.val+1] u.val).val
      rw [Function.iterate_succ_apply']
      rfl

theorem cycle_cover_to_matching (A : U → U → ℝ) (hA : dummyInvariant L A)
    (hdiag : ∀ x, A x x = 0) (hn : 0 < n)
    (π : Equiv.Perm U) (hv : ∀ u, L.valid u (π u)) (e : U) (he : L.layer e = 0) :
    ∃ P : Finset (LayerTeam L), LayerMatching L P ∧
      (∑ x, A x (π x)) = ∑ t ∈ P, teamCycleWeight L A e t := by
  classical
  let f := segmentTeam L π hv
  let I : Fin n := ⟨0, hn⟩
  let emb : layerFiber L π 0 ↪ LayerTeam L :=
    ⟨f, fun x y eq => segmentTeam_inj_at L π hv x y I (congrArg (fun t : LayerTeam L => t.val I) eq)⟩
  refine ⟨Finset.univ.map emb, ?_, ?_⟩
  · intro x hx y hy hxy i eq
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
    exact hxy (congrArg emb (segmentTeam_inj_at L π hv a b i eq))
  · rw [Finset.sum_map]
    change (∑ x, A x (π x)) = ∑ u, teamCycleWeight L A e (f u)
    have hactive : (∑ x, A x (π x)) = ∑ x : Active π, A x (π x) := by
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => π x ≠ x), A x (π x) :=
          (Finset.sum_filter_of_ne (fun x _ h => by contrapose! h; rw [h, hdiag])).symm
        _ = _ := Finset.sum_subtype (p := fun x => π x ≠ x) _ (by simp) (fun x => A x (π x))
    rw [hactive]
    rw [← Equiv.sum_comp (moved_segments L π hv) (fun x : Active π => A x (π x))]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun u _ => segment_weight L A hA π hv e he u)

/-- A single valid team cycle uses its return dummy once. Assignment
potentials telescope on the cyclic successor permutation. -/
private theorem covers_team_cycle (A : U → U → ℝ) (l r : U → ℝ)
    (hc : ∀ u v, L.valid u v → A u v ≤ l u + r v)
    (e : U) (he : L.layer e = 0) (hz : l e + r e = 0) (t : LayerTeam L) :
    teamCycleWeight L A e t ≤ ∑ i, (l (t.val i) + r (t.val i)) := by
  unfold teamCycleWeight
  let u := teamNode L e t
  have hs : (∑ i, r (u (finRotate (n+1) i))) = ∑ i, r (u i) :=
    Equiv.sum_comp (finRotate (n+1)) (fun i => r (u i))
  change (∑ i, A (u i) (u (finRotate (n+1) i))) ≤ _
  calc
    _ ≤ ∑ i, (l (u i) + r (u (finRotate (n+1) i))) :=
      Finset.sum_le_sum (fun i _ => hc _ _ (teamCycle_valid L e he t i))
    _ = ∑ i, (l (u i) + r (u i)) := by simp only [Finset.sum_add_distrib, hs]
    _ = _ := by rw [Fin.sum_univ_succ]; simp [u, teamNode, hz]

def activePlayers : Finset U := Finset.univ.filter (fun u => L.layer u ≠ 0)

/-- The usual team-core covering inequality certifies every feasible matching
weight, without any sign restriction on individual team values. -/
theorem matching_bound (p : U → ℝ) (h0 : ∀ u, 0 ≤ p u) (v : LayerTeam L → ℝ)
    (hv : ∀ t, v t ≤ ∑ i, p (t.val i)) (Q : Finset (LayerTeam L))
    (hQ : LayerMatching L Q) :
    (∑ t ∈ Q, v t) ≤ ∑ u ∈ activePlayers L, p u := by
  classical
  let S := Q ×ˢ (Finset.univ : Finset (Fin n))
  let f : LayerTeam L × Fin n → U := fun x => x.1.val x.2
  have hinj : Set.InjOn f (↑S : Set (LayerTeam L × Fin n)) := by
    rintro ⟨t,i⟩ ht ⟨u,j⟩ hu eq
    have htl : t ∈ Q := (Finset.mem_product.mp ht).1
    have hul : u ∈ Q := (Finset.mem_product.mp hu).1
    have hl : L.layer (t.val i) = L.layer (u.val j) :=
      congrArg L.layer eq
    rw [t.property i, u.property j] at hl
    have hi : i = j := Fin.ext (Nat.add_right_cancel hl)
    subst j
    have htq : t = u := not_not.mp (fun hne => hQ t htl u hul hne i eq)
    subst u
    rfl
  have hsub : S.image f ⊆ activePlayers L := by
    intro x hx
    obtain ⟨⟨t,i⟩, _, rfl⟩ := Finset.mem_image.mp hx
    simp [f, activePlayers, t.property]
  calc
    _ ≤ ∑ t ∈ Q, ∑ i, p (t.val i) := Finset.sum_le_sum (fun t _ => hv t)
    _ = ∑ x ∈ S, p (f x) := (Finset.sum_product Q Finset.univ (fun x => p (f x))).symm
    _ = ∑ u ∈ S.image f, p u := (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ activePlayers L, p u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => h0 u)

/-- Exact signed layered-flow payoff theorem in abstract finite layers.
The maximizing assignment decomposes into true disjoint teams, including
when several return dummies occur on a permutation orbit. Its dual supplies
nonnegative payoffs and an equality witness, not just an LP bound. -/
theorem signed_layered_payoff (A : U → U → ℝ) (hA : dummyInvariant L A)
    (hdiag : ∀ u, A u u = 0) (hn : 0 < n)
    (hsize : Fintype.card {u : U // L.layer u = 1} <
      Fintype.card {u : U // L.layer u = 0}) :
    ∃ (e : U) (p : U → ℝ) (P : Finset (LayerTeam L)), L.layer e = 0 ∧
      (∀ u, 0 ≤ p u) ∧ LayerMatching L P ∧
      (∀ t, teamCycleWeight L A e t ≤ ∑ i, p (t.val i)) ∧
      (∑ u ∈ activePlayers L, p u) = ∑ t ∈ P, teamCycleWeight L A e t := by
  classical
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_valid_permutation A L.valid
    (fun u => Or.inl rfl) hdiag
  obtain ⟨e, he, hfix⟩ := exists_idle_dummy L π hπ hn hsize
  obtain ⟨P, hm, hval⟩ := cycle_cover_to_matching L A hA hdiag hn π hπ e he
  obtain ⟨l, r, hcover, htight⟩ :=
    exists_signed_assignment_dual (masked A L.valid) π hopt
  have hcover' (u v : U) (h : L.valid u v) : A u v ≤ l u + r v := by
    simpa only [masked, if_pos h] using hcover u v
  have htight' (u : U) : l u + r (π u) = A u (π u) := by
    simpa only [masked, if_pos (hπ u)] using htight u
  let p : U → ℝ := fun u => l u + r u
  have hp (u : U) : 0 ≤ p u := hdiag u ▸ hcover' u u (Or.inl rfl)
  have hz : p e = 0 := by simpa only [p, hfix, hdiag] using htight' e
  have hc (t : LayerTeam L) : teamCycleWeight L A e t ≤ ∑ i, p (t.val i) :=
    covers_team_cycle L A l r hcover' e he hz t
  refine ⟨e, p, P, he, hp, hm, hc, le_antisymm ?_ (matching_bound L p hp _ hc P hm)⟩
  calc
    _ ≤ ∑ u, p u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hp u)
    _ = ∑ u, A u (π u) := by
      conv_rhs => simp only [← htight']
      simp only [p, Finset.sum_add_distrib, Equiv.sum_comp π r]
    _ = _ := hval

end TriMarket.Gaps.PathEntry

#print axioms TriMarket.Gaps.PathEntry.signed_layered_payoff
