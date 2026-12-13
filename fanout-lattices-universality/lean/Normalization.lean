import Structural

namespace FanoutLattice
open Function
open scoped Classical
variable {R L : Type*} [Fintype R] [DecidableEq R] [Fintype L] [Lattice L] [BoundedOrder L]

/-- The literal abstract fanout definition also permits vacuous pivot-in-tail rules. -/
structure RawRule (R : Type*) where
  pivot : R
  tail : Finset R
  nonempty : tail.Nonempty

def RawRule.Holds (r : RawRule R) (X : Finset R) : Prop :=
  r.pivot ∈ X → ∃ t∈r.tail, t∈X

def RawAllows (E : Set (RawRule R)) (X : Finset R) : Prop := ∀ r∈E, r.Holds X

def RawGood (E : Set (RawRule R)) (ord : Fin (Fintype.card R) ≃ R) : Prop :=
  ∀ r∈E, ∃ a∈r.tail, (ord.symm a).val<(ord.symm r.pivot).val

def Rule.forget (r : Rule R) : RawRule R := ⟨r.pivot,r.tail,r.nonempty⟩

def normalize (E : Set (RawRule R)) : Set (Rule R) := {r | r.forget∈E}

theorem normalized_allows (E : Set (RawRule R)) (X : Finset R) :
    Allows (normalize E) X ↔ RawAllows E X := by
  constructor
  · intro h r hr hp
    by_cases hTail : r.pivot∈r.tail
    · exact ⟨r.pivot,hTail,hp⟩
    · have he : (⟨r.pivot,r.tail,r.nonempty,hTail⟩ : Rule R) ∈ normalize E := hr
      exact h _ he hp
  · intro h r hr
    exact h r.forget hr

theorem normalized_good (E : Set (RawRule R)) (ord : Fin (Fintype.card R) ≃ R) (h : RawGood E ord) :
    GoodOrder (normalize E) ord :=
  fun r hr => h r.forget hr

theorem raw_good_any_presentation (E : Set (RawRule R)) (c : L → Finset R)
    (hOrd : ∀ x y, c x ⊆ c y ↔ x≤y)
    (hRange : ∀ X, RawAllows E X ↔ ∃ x, c x=X)
    (hGood : ∃ ord, RawGood E ord) :
    heightSteps L = Fintype.card (MI L) := by
  obtain ⟨ord,h⟩ := hGood
  exact any_good_fanout_implies_height_eq (normalize E) c hOrd
    (fun X => (normalized_allows E X).trans (hRange X)) ⟨ord,normalized_good E ord h⟩

theorem exists_coordinate_relabeling (F : JoinRepresentation L R)
    (hCard : Fintype.card R = Fintype.card (MI L)) :
    ∃ e : MI L ≃ R, ∀ (x : L) (m : MI L), e m ∈ F.code x ↔ m∈canonical x := by
  classical
  choose g hg using F.all_essential_coordinates
  have hInj : Injective g := fun a b he =>
    Subtype.ext ((hg a).symm.trans ((congrArg F.zeroPoint he).trans (hg b)))
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hInj,hCard.symm⟩)
  refine ⟨e,fun x m => ?_⟩
  have he : ¬ (e m ∈ F.code x) ↔ x≤m.val := by
    change g m ∉ F.code x ↔ x≤m.val
    rw [F.absent_iff_zeroPoint,hg]
  simp only [canonical,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem raw_image_allows (E : Set (Rule R)) (X : Finset R) :
    RawAllows (Rule.forget '' E) X ↔ Allows E X := by
  constructor
  · intro h r hr
    exact h r.forget ⟨r,hr,rfl⟩
  · intro h r hr
    obtain ⟨r,hr,rfl⟩ := hr
    exact h r hr

theorem raw_image_good (E : Set (Rule R)) (ord : Fin (Fintype.card R) ≃ R) (h : GoodOrder E ord) :
    RawGood (Rule.forget '' E) ord := by
  intro r hr
  obtain ⟨r,hr,rfl⟩ := hr
  exact h r hr

noncomputable def canonicalRawRules : Set (RawRule (MI L)) :=
  Rule.forget '' ValidRules (fun X => ∃ x : L, canonical x=X)

theorem canonical_raw_rules (X : Finset (MI L)) :
    RawAllows canonicalRawRules X ↔ ∃ x : L, canonical x=X :=
  (raw_image_allows _ _).trans (canonical_is_fanout X)

instance : Finite (RawRule R) := by
  apply Finite.of_injective (fun r : RawRule R => (r.pivot,r.tail))
  rintro ⟨p,t,h⟩ ⟨q,s,h'⟩ he
  cases (Prod.mk.inj he).1
  cases (Prod.mk.inj he).2
  rfl

noncomputable def canonical_raw_order_iso :
    L ≃o {X : Finset (MI L) // RawAllows canonicalRawRules X} where
  toEquiv := by
    let enc : L → {X : Finset (MI L) // RawAllows canonicalRawRules X} :=
      fun x => ⟨canonical x,(canonical_raw_rules _).mpr ⟨x,rfl⟩⟩
    apply Equiv.ofBijective enc
    constructor
    · intro a b he
      have h := congrArg Subtype.val he
      exact le_antisymm ((canonical_order _ _).mp (le_of_eq h)) ((canonical_order _ _).mp (le_of_eq h.symm))
    · rintro ⟨X,hX⟩
      obtain ⟨x,hx⟩ := (canonical_raw_rules X).mp hX
      exact ⟨x,Subtype.ext hx⟩
  map_rel_iff' := canonical_order _ _

theorem canonical_raw_good_iff_height_eq :
    (∃ ord, RawGood (canonicalRawRules (L := L)) ord) ↔
      heightSteps L=Fintype.card (MI L) := by
  constructor
  · exact raw_good_any_presentation canonicalRawRules canonical canonical_order canonical_raw_rules
  · intro h
    obtain ⟨ord,ho⟩ := canonical_good_iff_height_eq.mpr h
    exact ⟨ord,raw_image_good _ ord ho⟩

end FanoutLattice
#print axioms FanoutLattice.raw_good_any_presentation
#print axioms FanoutLattice.exists_coordinate_relabeling

#print axioms FanoutLattice.canonical_raw_rules
#print axioms FanoutLattice.canonical_raw_good_iff_height_eq

#print axioms FanoutLattice.canonical_raw_order_iso
