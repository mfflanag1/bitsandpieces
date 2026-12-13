import TreeCycle.Gaps.RootedDescendants
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace TriMarket.Gaps.TreeCut
noncomputable section

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The unique simple path towards the chosen root. -/
def rootPath (hG : G.IsTree) (r v : V) : G.Path v r :=
  (hG.connected v r).some.toPath

theorem rootPath_nil (hG : G.IsTree) (r : V) :
    (rootPath hG r r : G.Walk r r) = .nil :=
  congrArg Subtype.val
    (hG.isAcyclic.path_unique (rootPath hG r r) ⟨.nil,Walk.IsPath.nil⟩)

noncomputable def rankedTree (hG : G.IsTree) (r : V) : RankedParent V where
  root := r
  parent := fun v => (rootPath hG r v).val.snd
  height := fun v => (rootPath hG r v).val.length
  decreases := by
    intro v hvr
    let p : G.Path v r := rootPath hG r v
    have he : rootPath hG r p.val.snd = ⟨p.val.tail,p.isPath.tail⟩ :=
      hG.isAcyclic.path_unique _ _
    have hlen := Walk.length_tail_add_one (p := p.val) (Walk.not_nil_of_ne hvr)
    change (rootPath hG r p.val.snd).val.length < p.val.length
    rw [he]
    change p.val.tail.length < p.val.length
    omega

@[simp] theorem ranked_root (hG : G.IsTree) (r : V) : (rankedTree hG r).root = r := rfl

theorem tree_parent_adj (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    G.Adj v ((rankedTree hG r).parent v) :=
  Walk.adj_snd (Walk.not_nil_of_ne hv)

theorem tree_edge_oriented (hG : G.IsTree) (r : V) {u v : V} (h : G.Adj u v) :
    (u ≠ r ∧ (rankedTree hG r).parent u = v) ∨
    (v ≠ r ∧ (rankedTree hG r).parent v = u) := by
  let p := rootPath hG r u
  by_cases hm : v ∈ p.val.support
  · left
    refine ⟨?_,(hG.isAcyclic.eq_snd_of_adj_start p.isPath h hm).symm⟩
    intro he
    subst u
    change v ∈ (rootPath hG r r).val.support at hm
    rw [rootPath_nil hG r] at hm
    exact h.ne (Walk.mem_support_nil_iff.1 hm).symm
  · right
    have hv : v ≠ r := by
      intro he
      subst v
      exact hm p.val.end_mem_support
    let q : G.Path v r := ⟨p.val.cons h.symm, p.isPath.cons hm⟩
    have he : rootPath hG r v = q := hG.isAcyclic.path_unique _ _
    refine ⟨hv,?_⟩
    change (rootPath hG r v).val.snd = u
    rw [he]
    exact p.val.snd_cons h.symm

variable [Fintype V]

noncomputable def treeChart (hG : G.IsTree) (r : V) : RootedChart V :=
  (rankedTree hG r).toChart

@[simp] theorem treeChart_root (hG : G.IsTree) (r : V) : (treeChart hG r).root = r := rfl

theorem treeChart_parent_adj (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    G.Adj v ((treeChart hG r).parent v) := tree_parent_adj hG hv

theorem treeChart_orientation (hG : G.IsTree) (r : V) : Orientation (treeChart hG r) G :=
  fun _ _ h => tree_edge_oriented hG r h

theorem exists_tree_chart (hG : G.IsTree) (r : V) :
    ∃ C : RootedChart V, C.root = r ∧ Orientation C G ∧ ∀ v, v ≠ r → G.Adj v (C.parent v) :=
  ⟨treeChart hG r,rfl,treeChart_orientation hG r,fun _ h => treeChart_parent_adj hG h⟩

#print axioms exists_tree_chart

end
end TriMarket.Gaps.TreeCut

