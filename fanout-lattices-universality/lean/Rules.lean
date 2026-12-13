import LatticeCore

namespace FanoutLattice
open scoped Classical
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Thomas's nonempty-tail fanout implication, without matching labels. -/
structure Rule (R : Type*) where
  pivot : R
  tail : Finset R
  nonempty : tail.Nonempty
  pivot_not_tail : pivot ∉ tail

def Rule.Holds (r : Rule R) (X : Finset R) : Prop :=
  r.pivot ∈ X → ∃ t∈r.tail, t∈X

def Allows (E : Set (Rule R)) (X : Finset R) : Prop := ∀ r∈E, r.Holds X

theorem allows_empty (E : Set (Rule R)) : Allows E ∅ := by
  intro r _ hr
  simp at hr

theorem allows_univ (E : Set (Rule R)) : Allows E Finset.univ := by
  intro r _ _
  obtain ⟨t,ht⟩ := r.nonempty
  exact ⟨t,ht,Finset.mem_univ _⟩

theorem allows_union (E : Set (Rule R)) {X Y : Finset R} (hX : Allows E X) (hY : Allows E Y) :
    Allows E (X∪Y) := by
  intro r hr he
  rcases Finset.mem_union.mp he with (hx|hy)
  · obtain ⟨t,ht,hT⟩ := hX r hr hx
    exact ⟨t,ht,Finset.mem_union_left _ hT⟩
  · obtain ⟨t,ht,hT⟩ := hY r hr hy
    exact ⟨t,ht,Finset.mem_union_right _ hT⟩

def ValidRules (F : Finset R → Prop) : Set (Rule R) := {r | ∀ X, F X → r.Holds X}

theorem of_union_closed (F : Finset R → Prop) (h0 : F ∅) (h1 : F Finset.univ)
    (hU : ∀ X Y, F X → F Y → F (X∪Y)) (X : Finset R) :
    Allows (ValidRules F) X ↔ F X := by
  classical
  constructor
  · intro hAllow
    by_contra hNo
    let S : Finset (Finset R) := Finset.univ.filter (fun Z => F Z ∧ Z⊆X)
    let Y := S.biUnion id
    have hClosed (Q : Finset (Finset R)) (hq : Q ⊆ S) : F (Q.biUnion id) := by
      induction Q using Finset.induction_on with
      | empty => simpa using h0
      | insert P Q h' ih =>
        rw [Finset.biUnion_insert]
        exact hU _ _ ((Finset.mem_filter.mp (hq (Finset.mem_insert_self _ _))).2.1)
          (ih fun r hr => hq (Finset.mem_insert_of_mem hr))
    have hYX : Y⊆X := by
      intro r hr
      obtain ⟨Z,hZ,hrZ⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp hZ).2.2 hrZ
    have hNot : ¬X⊆Y := fun h => hNo (Finset.Subset.antisymm hYX h ▸ hClosed S (fun _ hz => hz))
    obtain ⟨p,hp,hY⟩ := Finset.not_subset.mp hNot
    have hProper : ¬Finset.univ ⊆ X := fun h => hNo (Finset.Subset.antisymm h (Finset.subset_univ _) ▸ h1)
    obtain ⟨t,_,ht⟩ := Finset.not_subset.mp hProper
    let r : Rule R := ⟨p,Finset.univ \ X,⟨t,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ht⟩⟩,
      fun he => (Finset.mem_sdiff.mp he).2 hp⟩
    have hSound : r ∈ ValidRules F := by
      intro Z hF hz
      by_contra hMiss
      have hSub : Z⊆X := by
        intro w hw
        by_contra he
        exact hMiss ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩,hw⟩
      have hS : Z∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF,hSub⟩
      exact hY (Finset.mem_biUnion.mpr ⟨Z,hS,hz⟩)
    obtain ⟨v,hv,hXV⟩ := hAllow r hSound hp
    exact (Finset.mem_sdiff.mp hv).2 hXV
  · intro h r hr
    exact hr X h

variable {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L]

def HasFanoutRange (F : JoinRepresentation L R) (E : Set (Rule R)) : Prop :=
  ∀ X, Allows E X ↔ ∃ x, F.code x=X

theorem representation_range_union (F : JoinRepresentation L R) (X Y : Finset R)
    (hX : ∃ x, F.code x=X) (hY : ∃ x, F.code x=Y) : ∃ x, F.code x=X∪Y := by
  obtain ⟨x,rfl⟩ := hX
  obtain ⟨y,rfl⟩ := hY
  exact ⟨x⊔y,F.sup_eq x y⟩

theorem canonical_is_fanout :
    HasFanoutRange (canonicalRep (L := L)) (ValidRules (fun X => ∃ x, canonical x=X)) := by
  apply of_union_closed
  · exact ⟨⊥,canonical_bot⟩
  · exact ⟨⊤,canonical_top⟩
  · exact representation_range_union canonicalRep

end FanoutLattice
#print axioms FanoutLattice.of_union_closed
#print axioms FanoutLattice.canonical_is_fanout
