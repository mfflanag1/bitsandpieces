import TreeCycle.Gaps.TreeOrientation

open scoped BigOperators
namespace TriMarket.Gaps.TreeCut

open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq J]

def edgeScore (A : J → J → ℝ) (σ : Equiv.Perm J) : ℝ :=
  ∑ j, A j (σ j)

def OptimalDiagonal (A : J → J → ℝ) : Prop :=
  ∀ σ : Equiv.Perm J, edgeScore A σ ≤ ∑ j, A j j

theorem exists_edge_optimum (A : J → J → ℝ) :
    ∃ σ : Equiv.Perm J, ∀ π, edgeScore A π ≤ edgeScore A σ := by
  classical
  have h : (univ : Finset (Equiv.Perm J)).Nonempty := ⟨Equiv.refl _,Finset.mem_univ _⟩
  obtain ⟨σ,_,hσ⟩ := Finset.exists_max_image univ (edgeScore A) h
  exact ⟨σ,fun π => hσ π (Finset.mem_univ π)⟩

def labelAlong (P : RankedParent V) (σ : V → Equiv.Perm J) (v : V) : Equiv.Perm J :=
  if h : v ≠ P.root then (labelAlong P σ (P.parent v)).trans (σ v) else Equiv.refl J
termination_by P.height v
decreasing_by exact P.decreases _ h

theorem labelAlong_child (P : RankedParent V) (σ : V → Equiv.Perm J) {v : V}
    (hv : v ≠ P.root) (j : J) :
    labelAlong P σ v j = σ v (labelAlong P σ (P.parent v) j) := by
  rw [labelAlong,dif_pos hv]
  rfl

def relabel (M : GMarket V J) (ρ : V → Equiv.Perm J) : GMarket V J where
  A u v i j := M.A u v (ρ u i) (ρ v j)

theorem relabel_onGraph {M : GMarket V J} {G : SimpleGraph V} (h : M.OnGraph G)
    (ρ : V → Equiv.Perm J) : (relabel M ρ).OnGraph G :=
  ⟨fun u v i j hh => h.1 u v (ρ u i) (ρ v j) hh,
    fun u v i j => h.2 u v (ρ u i) (ρ v j)⟩

theorem relabel_edge (C : RootedChart V) (M : GMarket V J)
    (ρ : V → Equiv.Perm J) (b : V) (i j : J) :
    MarketEdge C (relabel M ρ) b i j = MarketEdge C M b (ρ (C.parent b) i) (ρ b j) :=
  rfl

theorem optimalDiag_relabel_edge (P : RankedParent V) (M : GMarket V J)
    (σ : V → Equiv.Perm J) {b : V} (hb : b ≠ P.root)
    (hσ : ∀ π, edgeScore (MarketEdge P.toChart M b) π ≤ edgeScore (MarketEdge P.toChart M b) (σ b)) :
    OptimalDiagonal (MarketEdge P.toChart (relabel M (labelAlong P σ)) b) := by
  intro π
  let a := labelAlong P σ (P.parent b)
  let c := labelAlong P σ b
  let F := MarketEdge P.toChart M b
  let ψ : Equiv.Perm J := a.symm.trans (π.trans c)
  have hleft : (∑ i, F (a i) (c (π i))) = edgeScore F ψ := by
    unfold edgeScore
    have he := Equiv.sum_comp a (fun j => F j (ψ j))
    simpa [ψ] using he
  have hright : (∑ i, F (a i) (c i)) = edgeScore F (σ b) := by
    unfold edgeScore
    have hopp : ∀ j, c j = σ b (a j) := labelAlong_child P σ hb
    simpa [hopp] using (Equiv.sum_comp a (fun j => F j (σ b j)))
  change (∑ i, F (a i) (c (π i))) ≤ ∑ i, F (a i) (c i)
  rw [hleft,hright]
  exact hσ ψ

theorem ranked_exists_aligned (P : RankedParent V) (M : GMarket V J) :
    ∃ ρ : V → Equiv.Perm J, ∀ b, b ≠ P.root →
      OptimalDiagonal (MarketEdge P.toChart (relabel M ρ) b) := by
  classical
  choose σ hσ using fun b => exists_edge_optimum (MarketEdge P.toChart M b)
  exact ⟨labelAlong P σ,fun b hb => optimalDiag_relabel_edge P M σ hb (hσ b)⟩

theorem tree_exists_aligned (G : SimpleGraph V) (hG : G.IsTree) (r : V) (M : GMarket V J) :
    ∃ ρ : V → Equiv.Perm J, ∀ b, b ≠ r →
      OptimalDiagonal (MarketEdge (treeChart hG r) (relabel M ρ) b) :=
  ranked_exists_aligned (rankedTree hG r) M

#print axioms tree_exists_aligned

end
end TriMarket.Gaps.TreeCut

