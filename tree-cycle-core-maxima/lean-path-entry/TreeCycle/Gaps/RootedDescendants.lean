import TreeCycle.Gaps.RootedTreeCut

open scoped BigOperators
namespace TriMarket.Gaps.TreeCut

open Finset
noncomputable section
set_option linter.unusedVariables false

structure RankedParent (V : Type*) where
  root : V
  parent : V → V
  height : V → ℕ
  decreases : ∀ v, v ≠ root → height (parent v) < height v

namespace RankedParent

variable {V : Type*} [DecidableEq V] (P : RankedParent V)

def Desc (P : RankedParent V) (b v : V) : Prop :=
  v = b ∨ (if h : v ≠ P.root then Desc P b (P.parent v) else False)
termination_by P.height v
decreasing_by exact P.decreases v h

theorem desc_self (v : V) : P.Desc v v := by rw [Desc]; exact Or.inl rfl

theorem desc_root_iff (b : V) : P.Desc b P.root ↔ P.root = b := by rw [Desc]; simp

theorem desc_via_parent {b v : V} (hv : v ≠ P.root) (hne : v ≠ b) :
    P.Desc b v ↔ P.Desc b (P.parent v) := by rw [Desc,dif_pos hv,or_iff_right hne]

theorem desc_step {b v : V} (hv : v ≠ P.root) (h : P.Desc b (P.parent v)) : P.Desc b v := by
  rw [Desc,dif_pos hv]
  exact Or.inr h

theorem desc_all_root (P : RankedParent V) (v : V) : P.Desc P.root v := by
  by_cases he : v = P.root
  · subst v
    exact P.desc_self P.root
  · exact P.desc_step he (P.desc_all_root (P.parent v))
termination_by P.height v
decreasing_by exact P.decreases _ he

theorem desc_height_le (P : RankedParent V) (b v : V) (h : P.Desc b v) :
    P.height b ≤ P.height v := by
  by_cases he : v = b
  · subst v
    exact le_rfl
  · have hv : v ≠ P.root := by
      intro e
      subst v
      exact he ((P.desc_root_iff b).1 h)
    exact (P.desc_height_le b (P.parent v) ((P.desc_via_parent hv he).1 h)).trans
      (P.decreases v hv).le
termination_by P.height v
decreasing_by exact P.decreases _ hv

theorem parent_not_desc {b : V} (hb : b ≠ P.root) : ¬ P.Desc b (P.parent b) := by
  intro h
  exact (Nat.not_le_of_lt (P.decreases b hb)) (P.desc_height_le _ _ h)

theorem desc_of_child_exists (P : RankedParent V) {v : V} (w : V)
    (h : P.Desc v w) (hne : w ≠ v) :
    ∃ b, b ≠ P.root ∧ P.parent b = v ∧ P.Desc b w := by
  have hw : w ≠ P.root := by
    intro e
    subst w
    exact hne ((P.desc_root_iff v).1 h)
  by_cases he : P.parent w = v
  · exact ⟨w,hw,he,P.desc_self w⟩
  · obtain ⟨b,hb,hbp,hbd⟩ := P.desc_of_child_exists (P.parent w)
      ((P.desc_via_parent hw hne).1 h) he
    exact ⟨b,hb,hbp,P.desc_step hw hbd⟩
termination_by P.height w
decreasing_by exact P.decreases _ hw

theorem desc_of_child (P : RankedParent V) {v b : V} (w : V)
    (hb : b ≠ P.root) (hbp : P.parent b = v) (h : P.Desc b w) : P.Desc v w := by
  by_cases he : w = b
  · subst w
    exact P.desc_step hb (hbp ▸ P.desc_self (P.parent b))
  · have hw : w ≠ P.root := by
      intro e
      subst w
      exact he ((P.desc_root_iff b).1 h)
    exact P.desc_step hw (P.desc_of_child (P.parent w) hb hbp ((P.desc_via_parent hw he).1 h))
termination_by P.height w
decreasing_by exact P.decreases _ hw

theorem sibling_desc_unique (P : RankedParent V) {b c : V} (w : V)
    (hb : b ≠ P.root) (hc : c ≠ P.root) (hp : P.parent b = P.parent c)
    (hbd : P.Desc b w) (hcd : P.Desc c w) : b = c := by
  by_cases he : b = c
  · exact he
  by_cases hwb : w = b
  · subst w
    have ht := (P.desc_via_parent hb he).1 hcd
    have hh : P.Desc c (P.parent c) := hp ▸ ht
    exact (P.parent_not_desc hc hh).elim
  by_cases hwc : w = c
  · subst w
    have ht := (P.desc_via_parent hc (Ne.symm he)).1 hbd
    have hh : P.Desc b (P.parent b) := hp.symm ▸ ht
    exact (P.parent_not_desc hb hh).elim
  have hw : w ≠ P.root := by
    intro e
    subst w
    exact hwb ((P.desc_root_iff b).1 hbd)
  exact P.sibling_desc_unique (P.parent w) hb hc hp
    ((P.desc_via_parent hw hwb).1 hbd) ((P.desc_via_parent hw hwc).1 hcd)
termination_by P.height w
decreasing_by exact P.decreases _ hw

variable [Fintype V]

noncomputable def subtree (b : V) : Finset V := by
  classical
  exact Finset.univ.filter (P.Desc b)

theorem mem_subtree (b w : V) : w ∈ P.subtree b ↔ P.Desc b w := by
  classical
  simp [subtree]

theorem subtree_partition (v : V) :
    P.subtree v = insert v ((children P.root P.parent v).biUnion P.subtree) := by
  classical
  ext w
  simp only [P.mem_subtree,Finset.mem_insert,Finset.mem_biUnion,children,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    by_cases hne : w = v
    · exact Or.inl hne
    · obtain ⟨b,hb,hbp,hbd⟩ := P.desc_of_child_exists w h hne
      exact Or.inr ⟨b,⟨hb,hbp⟩,hbd⟩
  · rintro (rfl | ⟨b,⟨hb,hbp⟩,hbd⟩)
    · exact P.desc_self w
    · exact P.desc_of_child w hb hbp hbd

theorem not_mem_childSubtrees (v : V) :
    v ∉ (children P.root P.parent v).biUnion P.subtree := by
  intro he
  obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.1 he
  have hh : b ≠ P.root ∧ P.parent b = v := (Finset.mem_filter.1 hb).2
  have hd : P.Desc b (P.parent b) := hh.2.symm ▸ (P.mem_subtree b v).1 hv
  exact P.parent_not_desc hh.1 hd

theorem childSubtrees_disjoint (v : V) :
    (↑(children P.root P.parent v) : Set V).PairwiseDisjoint P.subtree := by
  intro b hb c hc hne
  change b ∈ children P.root P.parent v at hb
  change c ∈ children P.root P.parent v at hc
  have hbb := (Finset.mem_filter.1 hb).2
  have hcc := (Finset.mem_filter.1 hc).2
  change Disjoint (P.subtree b) (P.subtree c)
  rw [Finset.disjoint_left]
  intro w hwb hwc
  exact hne (P.sibling_desc_unique w hbb.1 hcc.1 (hbb.2.trans hcc.2.symm)
    ((P.mem_subtree b w).1 hwb) ((P.mem_subtree c w).1 hwc))

noncomputable def toChart : RootedChart V := by
  refine chart_of_partition P.root P.parent P.subtree ?_ P.subtree_partition
    P.not_mem_childSubtrees P.childSubtrees_disjoint ?_ ?_
  · ext v
    exact iff_of_true ((P.mem_subtree _ _).2 (P.desc_all_root v)) (by simp)
  · exact fun b hb h => P.parent_not_desc hb ((P.mem_subtree _ _).1 h)
  · intro b v _ hv hne
    rw [P.mem_subtree,P.mem_subtree]
    exact (P.desc_via_parent hv hne).symm

@[simp] theorem chart_root : P.toChart.root = P.root := rfl
@[simp] theorem chart_parent (v : V) : P.toChart.parent v = P.parent v := rfl
@[simp] theorem chart_subtree (v : V) : P.toChart.subtree v = P.subtree v := rfl

#print axioms toChart

end RankedParent
end
end TriMarket.Gaps.TreeCut

