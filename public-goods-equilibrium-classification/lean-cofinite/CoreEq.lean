import Wiring

namespace CofiniteGoods
open scoped Classical
variable {C D : Type*} [Fintype C] [Fintype D]

theorem coreOwner_inj : Function.Injective (coreOwner (C := C) (D := D)) := by
  rintro (w|c) (v|d) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · cases Prod.mk.inj (Sum.inr.inj h) |>.1
    rfl

theorem multiplicity_one_of_owner {U P : Type*} [Fintype P] (owner : P → U)
    (hinj : Function.Injective owner) (i : P) :
    pinMultiplicity owner (owner i) = 1 := by
  classical
  unfold pinMultiplicity
  have he : Finset.univ.filter (fun p => owner p=owner i) = {i} := by
    ext p
    simp [hinj.eq_iff]
  rw [he,Finset.card_singleton]

theorem multiplicity_zero_of_no_owner {U P : Type*} [Fintype P] (owner : P → U)
    (u : U) (h : ∀ i, owner i≠u) : pinMultiplicity owner u = 0 := by
  classical
  unfold pinMultiplicity
  simp [h]

theorem core_wire_pin (w : Wires C D) :
    pinMultiplicity (coreOwner (C := C) (D := D)) (.inl w) = bit (hasOwnPin w) := by
  classical
  cases h : hasOwnPin w
  · change pinMultiplicity (coreOwner (C := C) (D := D)) (.inl w) = 0
    apply multiplicity_zero_of_no_owner
    rintro (v|c) he
    · have hV : v.val=w := Sum.inl.inj he
      have hv := v.property
      rw [hV,h] at hv
      contradiction
    · cases he
  · exact multiplicity_one_of_owner _ coreOwner_inj (.inl ⟨w,h⟩)

theorem core_clause_pin (c : C) (l : Fin 5) :
    pinMultiplicity (coreOwner (D := D)) (.inr (c,l)) = if l=3 then 1 else 0 := by
  classical
  by_cases hl : l=3
  · subst l
    simpa [coreOwner] using multiplicity_one_of_owner (coreOwner (D := D)) coreOwner_inj (.inr c)
  · rw [if_neg hl]
    apply multiplicity_zero_of_no_owner
    rintro (v|d) he
    · cases he
    · exact hl ((Prod.mk.inj (Sum.inr.inj he)).2.symm)

theorem core_equations (H : SimpleGraph (Wires C D)) (T : ℕ → Bool)
    (x : CoreV C D → Bool) :
    PinAdjustedEq (coreGraph H) coreOwner T x ↔
      (∀ w, x (.inl w) = T (count H (fun v => x (.inl v)) w + centerBonus x w + bit (hasOwnPin w))) ∧
      (∀ c, AMO T (x (.inl (port c false 0))) (x (.inl (port c false 1))) (x (.inl (port c false 2)))
        (x (.inr (c,0))) (x (.inr (c,1))) (x (.inr (c,2)))) ∧
      (∀ c, ORConnector T (x (.inl (port c true 0))) (x (.inl (port c true 1))) (x (.inl (port c true 2)))
        (x (.inr (c,3))) (x (.inr (c,4)))) := by
  have hw (w : Wires C D) :
      count (coreGraph H) x (.inl w) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inl w) =
        count H (fun v => x (.inl v)) w + centerBonus x w + bit (hasOwnPin w) := by
    rw [count_core_wire,core_wire_pin]
  have h0 (c : C) :
      count (coreGraph H) x (.inr (c,0)) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inr (c,0)) =
      clauseCount x c false + bit (x (.inr (c,1))) := by
    rw [count_core_clause,core_clause_pin]
    simp [clauseOutside,clauseInside]
  have h1 (c : C) :
      count (coreGraph H) x (.inr (c,1)) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inr (c,1)) =
      bit (x (.inr (c,0))) + bit (x (.inr (c,2))) := by
    rw [count_core_clause,core_clause_pin]
    simp [clauseOutside,clauseInside]
  have h2 (c : C) :
      count (coreGraph H) x (.inr (c,2)) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inr (c,2)) =
      bit (x (.inr (c,1))) := by
    rw [count_core_clause,core_clause_pin]
    simp [clauseOutside,clauseInside]
  have h3 (c : C) :
      count (coreGraph H) x (.inr (c,3)) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inr (c,3)) =
      clauseCount x c true + 1 + bit (x (.inr (c,4))) := by
    rw [count_core_clause,core_clause_pin]
    change clauseCount x c true + bit (x (.inr (c,4))) + 1 = _
    omega
  have h4 (c : C) :
      count (coreGraph H) x (.inr (c,4)) + pinMultiplicity (coreOwner (C := C) (D := D)) (.inr (c,4)) =
      bit (x (.inr (c,3))) := by
    rw [count_core_clause,core_clause_pin]
    simp [clauseOutside,clauseInside]
  constructor
  · intro h
    exact ⟨fun w => hw w ▸ h (.inl w),
      fun c => ⟨h0 c ▸ h (.inr (c,0)),h1 c ▸ h (.inr (c,1)),h2 c ▸ h (.inr (c,2))⟩,
      fun c => ⟨h3 c ▸ h (.inr (c,3)),h4 c ▸ h (.inr (c,4))⟩⟩
  · rintro ⟨hW,hA,hC⟩ (w|⟨c,l⟩)
    · exact (hw w).symm ▸ hW w
    · fin_cases l
      · exact (h0 c).symm ▸ (hA c).1
      · exact (h1 c).symm ▸ (hA c).2.1
      · exact (h2 c).symm ▸ (hA c).2.2
      · exact (h3 c).symm ▸ (hC c).1
      · exact (h4 c).symm ▸ (hC c).2

end CofiniteGoods
#print axioms CofiniteGoods.core_equations
