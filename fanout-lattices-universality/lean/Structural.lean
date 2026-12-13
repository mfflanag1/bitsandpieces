import Chain

namespace FanoutLattice
open Function
open scoped Classical

variable {L R : Type*} [Fintype L] [Lattice L] [BoundedOrder L]
  [Fintype R] [DecidableEq R]

theorem rule_injective : Injective (fun r : Rule R => (r.pivot,r.tail)) := by
  rintro ⟨p,t,h,e⟩ ⟨q,s,h',e'⟩ he
  cases (Prod.mk.inj he).1
  cases (Prod.mk.inj he).2
  rfl

instance : Finite (Rule R) := Finite.of_injective _ rule_injective

/-- An order identification with *the whole* family automatically
preserves joins since the fanout family is union-closed. -/
noncomputable def fromFanoutOrder (E : Set (Rule R)) (c : L → Finset R)
    (hOrd : ∀ x y, c x ⊆ c y ↔ x≤y)
    (hRange : ∀ X, Allows E X ↔ ∃ x, c x=X) : JoinRepresentation L R where
  code := c
  order_iff := hOrd
  sup_eq := by
    intro x y
    obtain ⟨z,hz⟩ := (hRange _).mp (allows_union E ((hRange _).mpr ⟨x,rfl⟩) ((hRange _).mpr ⟨y,rfl⟩))
    have hL : x⊔y≤z := sup_le
      ((hOrd x z).mp (hz.symm ▸ Finset.subset_union_left))
      ((hOrd y z).mp (hz.symm ▸ Finset.subset_union_right))
    have hR : z≤x⊔y := (hOrd _ _).mp (hz ▸ Finset.union_subset
      ((hOrd _ _).mpr le_sup_left) ((hOrd _ _).mpr le_sup_right))
    exact (le_antisymm hL hR) ▸ hz
  bot_eq := by
    obtain ⟨z,hz⟩ := (hRange _).mp (allows_empty E)
    exact Finset.Subset.antisymm (hz ▸ ((hOrd (⊥ : L) z).mpr bot_le)) (Finset.empty_subset _)
  top_eq := by
    obtain ⟨z,hz⟩ := (hRange _).mp (allows_univ E)
    exact Finset.Subset.antisymm (Finset.subset_univ _) (hz ▸ ((hOrd z (⊤ : L)).mpr le_top))

theorem arbitrary_fanout_minimum (E : Set (Rule R)) (c : L → Finset R)
    (hOrd : ∀ x y, c x ⊆ c y ↔ x≤y)
    (hRange : ∀ X, Allows E X ↔ ∃ x, c x=X) :
    Fintype.card (MI L)≤Fintype.card R :=
  (fromFanoutOrder E c hOrd hRange).minimal_coordinate_count

/-- The maximum number of strict steps in an increasing chain. -/
noncomputable def heightSteps (L : Type*) [Fintype L] [Lattice L] : ℕ :=
  Nat.findGreatest (HasChainSteps L) (Fintype.card L)

theorem chain_steps_le_card {n : ℕ} (h : HasChainSteps L n) : n≤Fintype.card L := by
  obtain ⟨f,hf⟩ := h
  have hc := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hc
  omega

theorem height_achieved : HasChainSteps L (heightSteps L) := by
  classical
  have h0 : HasChainSteps L 0 := by
    refine ⟨fun _ => (⊥ : L),fun i j h => ?_⟩
    exact (h.ne (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim
  exact Nat.findGreatest_spec (P := HasChainSteps L) (Nat.zero_le _) h0

theorem chain_steps_le_height {n : ℕ} (h : HasChainSteps L n) : n≤heightSteps L :=
  Nat.le_findGreatest (P := HasChainSteps L) (chain_steps_le_card h) h

theorem height_le_meetIrred_count : heightSteps L ≤ Fintype.card (MI L) :=
  chain_steps_le_coordinates canonicalRep height_achieved

theorem canonical_good_iff_height_eq :
    (∃ ord, GoodOrder (ValidRules (fun X => ∃ x : L, canonical x=X)) ord) ↔
      heightSteps L=Fintype.card (MI L) := by
  rw [canonical_good_iff_max_chain]
  exact ⟨fun h => le_antisymm height_le_meetIrred_count (chain_steps_le_height h),
    fun h => h ▸ height_achieved⟩

theorem any_good_fanout_implies_height_eq (E : Set (Rule R)) (c : L → Finset R)
    (hOrd : ∀ x y, c x ⊆ c y ↔ x≤y)
    (hRange : ∀ X, Allows E X ↔ ∃ x, c x=X)
    (hGood : ∃ ord, GoodOrder E ord) : heightSteps L=Fintype.card (MI L) := by
  let F := fromFanoutOrder E c hOrd hRange
  have hR : HasFanoutRange F E := hRange
  have hC := (goodOrder_iff_full_chain F E hR).mp hGood
  have he := good_fanout_forces_minimum F E hR hGood
  exact le_antisymm height_le_meetIrred_count (he ▸ chain_steps_le_height hC)

end FanoutLattice
#print axioms FanoutLattice.arbitrary_fanout_minimum
#print axioms FanoutLattice.canonical_good_iff_height_eq
#print axioms FanoutLattice.any_good_fanout_implies_height_eq
