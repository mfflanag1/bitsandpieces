import TreeCycle.Gaps.TreeAlignment
import Mathlib.GroupTheory.Perm.List

open scoped BigOperators
namespace TriMarket.Gaps.TreeCut.AssignDual

open Finset
noncomputable section
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J]

def walkCost (c : J → J → ℝ) (a : J) : List J → J → ℝ
  | [], b => c a b
  | i::xs, b => c a i + walkCost c i xs b

theorem walkCost_join (c : J → J → ℝ) (a i b : J) (l r : List J) :
    walkCost c a (l ++ i::r) b = walkCost c a l i + walkCost c i r b := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [walkCost,ih,add_assoc]

theorem walkCost_eq_cycle_sum (c : J → J → ℝ) (σ : Equiv.Perm J) (a : J)
    (l : List J) (b : J) (hchain : (a::l).IsChain (fun x y => σ x = y))
    (hclose : σ ((a::l).getLast (by simp)) = b) :
    walkCost c a l b = ((a::l).map fun i => c i (σ i)).sum := by
  induction l generalizing a with
  | nil =>
    simp at hclose
    simp [walkCost,hclose]
  | cons i l ih =>
    obtain ⟨hstep,hrest⟩ := List.isChain_cons_cons.1 hchain
    have hc : σ ((i::l).getLast (by simp)) = b := by
      simpa only [List.getLast_cons_cons] using hclose
    simp only [walkCost,List.map_cons,List.sum_cons,hstep]
    rw [ih i hrest hc]
    simp

theorem list_sum_eq_finset (f : J → ℝ) (l : List J) (h : l.Nodup) :
    (l.map f).sum = ∑ j ∈ l.toFinset, f j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : i ∉ l.toFinset := by simpa using h.notMem
    simp [Finset.sum_insert hi,ih h.of_cons]

theorem simple_cycle_nonpositive (c : J → J → ℝ)
    (hdiag : ∀ j, c j j = 0)
    (h : ∀ σ : Equiv.Perm J, (∑ j, c j (σ j)) ≤ 0)
    (a : J) (l : List J) (hn : (a::l).Nodup) :
    walkCost c a l a ≤ 0 := by
  let p := (a::l).formPerm
  have ch : (a::l).IsChain (fun x y => p x = y) :=
    List.isChain_iff_getElem.2 fun i hi => List.formPerm_apply_lt_getElem _ hn i hi
  have hc : p ((a::l).getLast (by simp)) = a := List.formPerm_apply_getLast a l
  rw [walkCost_eq_cycle_sum c p a l a ch hc, list_sum_eq_finset _ _ hn]
  rw [Finset.sum_subset (Finset.subset_univ _) (by
    intro j _ hj
    have hj' : j ∉ (a::l) := by simpa using hj
    have hp : p j = j := List.formPerm_apply_of_notMem hj'
    rw [hp,hdiag])]
  exact h p

theorem split_duplicate (l : List J) (h : ¬l.Nodup) :
    ∃ a pre mid tail, l = pre ++ (a :: (mid ++ (a :: tail))) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨mid,tail,he⟩ := List.append_of_mem ha
      exact ⟨a,[],mid,tail,by simp [he]⟩
    · have hn : ¬l.Nodup := fun hh => h (List.nodup_cons.2 ⟨ha,hh⟩)
      obtain ⟨b,pre,mid,tail,he⟩ := ih hn
      exact ⟨b,a::pre,mid,tail,by simp [he]⟩

theorem closed_walk_nonpositive (c : J → J → ℝ)
    (hdiag : ∀ j, c j j = 0) (h : ∀ σ : Equiv.Perm J, (∑ j, c j (σ j)) ≤ 0)
    (a : J) (l : List J) : walkCost c a l a ≤ 0 := by
  by_cases ha : a ∈ l
  · obtain ⟨pre,post,he⟩ := List.append_of_mem ha
    have h₁ := closed_walk_nonpositive c hdiag h a pre
    have h₂ := closed_walk_nonpositive c hdiag h a post
    rw [he,walkCost_join]
    exact add_nonpos h₁ h₂
  by_cases hn : l.Nodup
  · exact simple_cycle_nonpositive c hdiag h a l (List.nodup_cons.2 ⟨ha,hn⟩)
  · obtain ⟨b,pre,mid,post,he⟩ := split_duplicate l hn
    have h₁ := closed_walk_nonpositive c hdiag h a (pre ++ b::post)
    have h₂ := closed_walk_nonpositive c hdiag h b mid
    rw [walkCost_join] at h₁
    rw [he,walkCost_join,walkCost_join]
    linarith
termination_by l.length
decreasing_by all_goals (simp [he] <;> omega)

def increments (A : J → J → ℝ) (i j : J) : ℝ := A i j - A i i

def pathCosts (A : J → J → ℝ) (j : J) : Set ℝ :=
  {x | ∃ i l, x = walkCost (increments A) i l j}

theorem zero_mem_pathCosts (A : J → J → ℝ) (j : J) : 0 ∈ pathCosts A j :=
  ⟨j,[],by simp [walkCost,increments]⟩

theorem pathCosts_upper (A : J → J → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (h : OptimalDiagonal A) (j : J) (p : ℝ) (hp : p ∈ pathCosts A j) :
    p ≤ A j j := by
  obtain ⟨i,l,rfl⟩ := hp
  have hperm (σ : Equiv.Perm J) : (∑ i, increments A i (σ i)) ≤ 0 := by
    unfold increments
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.2 (h σ)
  have hc := closed_walk_nonpositive (increments A) (by simp [increments]) hperm i (l ++ [j])
  change walkCost (increments A) i (l ++ j::[]) i ≤ 0 at hc
  rw [walkCost_join] at hc
  simp only [walkCost,increments] at hc
  linarith [hn j i]

theorem exists_nonnegative_edge_dual (A : J → J → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (h : OptimalDiagonal A) :
    ∃ l r : J → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ j, 0 ≤ r j) ∧
      (∀ i j, A i j ≤ l i + r j) ∧ (∀ i, l i+r i = A i i) := by
  let r : J → ℝ := fun j => sSup (pathCosts A j)
  let l : J → ℝ := fun i => A i i-r i
  have hbounded (j : J) : BddAbove (pathCosts A j) := ⟨A j j,pathCosts_upper A hn h j⟩
  have h0 (j : J) : 0 ≤ r j := le_csSup (hbounded j) (zero_mem_pathCosts A j)
  have hhigh (j : J) : r j ≤ A j j :=
    csSup_le ⟨0,zero_mem_pathCosts A j⟩ (pathCosts_upper A hn h j)
  refine ⟨l,r,fun i => sub_nonneg.2 (hhigh i),h0,?_ ,fun i => by dsimp [l]; ring⟩
  intro i j
  have hb : r i ≤ r j - increments A i j := by
    apply csSup_le ⟨0,zero_mem_pathCosts A i⟩
    rintro p ⟨u,ls,rfl⟩
    have hm : walkCost (increments A) u ls i + increments A i j ∈ pathCosts A j := by
      refine ⟨u,ls ++ i::[],?_⟩
      rw [walkCost_join]
      rfl
    exact le_sub_iff_add_le.2 (le_csSup (hbounded j) hm)
  dsimp [l]
  unfold increments at hb
  linarith

#print axioms exists_nonnegative_edge_dual

end
end TriMarket.Gaps.TreeCut.AssignDual

