import Tracks
import BaseEquiv

namespace CofiniteGoods
open scoped Classical
variable {C A : Type*} [Fintype C] [Fintype A]

noncomputable def reductionGraph (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g) :
    SimpleGraph (CoreV C (TrackPadding formula g) ⊕ PinKeys C (TrackPadding formula g) × PinV g) :=
  exactWireCore (trackGraph formula g (by omega)) g hg

theorem reduction_graph_iff (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g)
    (T : ℕ → Bool) (hT : PrefixOK T) :
    (∃ x, Equilibrium (reductionGraph formula g hg) T x) ↔
      ∃ value, SatisfiesExactOne formula value := by
  have hp : 0<g := by omega
  exact supplied_connector_realizes_SAT formula (trackGraph formula g hp) (wireVar formula g hp)
    (track_port_var formula g hp) (fun {_ _} => track_same_var formula g hp)
    (track_nonempty formula g hp) (track_fiber_connected formula g hp)
    (track_degree formula g hp) g hg T hT

theorem count_core_bound_eqport {D : Type*} [Fintype D] (H : SimpleGraph (Wires C D))
    (hdegree : ∀ x w, count H x w ≤ 2) (u : CoreV C D) :
    count (coreGraph H) (fun _ => true) u + pinMultiplicity coreOwner u ≤ 5 := by
  rcases u with (w|⟨c,l⟩)
  · rw [count_core_wire,core_wire_pin]
    have hl := hdegree (fun _ => true) w
    have h1 : centerBonus (fun _ => true) w ≤ 1 := by rcases w with (⟨c,b,i⟩|w) <;> simp [centerBonus,bit]
    have h2 : bit (hasOwnPin w) ≤ 1 := by cases hasOwnPin w <;> decide
    change count H (fun _ => true) w + centerBonus (fun _ => true) w + bit (hasOwnPin w) ≤ _
    omega
  · rw [count_core_clause,core_clause_pin]
    fin_cases l <;> simp [clauseOutside,clauseInside,clauseCount,count3,bit] <;> decide

theorem attached_core_count_bound {U P : Type*} [Fintype U] [Fintype P]
    (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (hdegree : ∀ u, count G (fun _ => true) u + pinMultiplicity owner u ≤ 5)
    (x : U ⊕ (P × PinV n) → Bool) (v : U ⊕ (P × PinV n)) :
    count (pinAttached G owner n hn) x v ≤ 5 := by
  classical
  rcases v with (u|⟨p,i|⟨i,b⟩⟩)
  · let y : U ⊕ (P × PinV n) → Bool := extendPins (fun _ => true)
    have hSub : activeNeighbors (pinAttached G owner n hn) x (.inl u) ⊆
        activeNeighbors (pinAttached G owner n hn) y (.inl u) := by
      rintro (v|⟨p,i|i⟩) hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1,rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1,rfl⟩
      · exact ((Finset.mem_filter.mp hv).2.1).elim
    have hCard := Finset.card_le_card hSub
    change count (pinAttached G owner n hn) x (.inl u) ≤
      count (pinAttached G owner n hn) y (.inl u) at hCard
    rw [pinAttached_core_count G owner n hn y (fun _ _ => rfl)] at hCard
    exact hCard.trans (hdegree u)
  · exact pin_ring_count_le_five G owner n hn x p i
  · change count (pinAttached G owner n hn) x (pinLeaf p i b) ≤ 5
    rw [pinLeaf_count]
    cases x (ring p i.val) <;> decide

theorem reduction_graph_max_degree (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g) (x) (v) :
    count (reductionGraph formula g hg) x v ≤ 5 :=
  attached_core_count_bound _ coreOwner g hg
    (count_core_bound_eqport _ (track_degree formula g (by omega))) x v

theorem reduction_graph_nontrivial_iff [Nonempty C] (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g)
    (T : ℕ → Bool) (hT : PrefixOK T) :
    (∃ x, Equilibrium (reductionGraph formula g hg) T x ∧ Nontrivial x) ↔
      ∃ value, SatisfiesExactOne formula value := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact (reduction_graph_iff formula g hg T hT).mp ⟨x,hx⟩
  · intro h
    obtain ⟨x,hx⟩ := (reduction_graph_iff formula g hg T hT).mpr h
    refine ⟨x,hx,?_⟩
    by_contra hn
    have hz (u : _) : x u = false := Bool.eq_false_iff.mpr (fun hu => hn ⟨u,hu⟩)
    obtain ⟨c⟩ := ‹Nonempty C›
    have he := hx (.inl (.inr (c,0)))
    have h0 : T 0=true := hT 0 (by decide)
    simp [hz,count,activeNeighbors,h0] at he

end CofiniteGoods
#print axioms CofiniteGoods.reduction_graph_iff
#print axioms CofiniteGoods.reduction_graph_max_degree
#print axioms CofiniteGoods.reduction_graph_nontrivial_iff
