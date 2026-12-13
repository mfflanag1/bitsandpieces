import CycleOps

namespace CofiniteGoods
open Function
open scoped Classical
variable {U P : Type*} [Fintype U] [Fintype P]

def inPin (p : P) : U ⊕ (P × PinV n) → Prop
  | .inl _ => False
  | .inr (q,_) => q=p

theorem pin_cut (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n) (p : P)
    (u v : U ⊕ (P × PinV n)) (hu : inPin p u) (hv : ¬ inPin p v)
    (h : (pinAttached G owner n hn).Adj u v) :
    u = ring p ⟨0,by omega⟩ ∧ v = .inl (owner p) := by
  rcases u with (u|⟨q,i|i⟩)
  · exact hu.elim
  · change q=p at hu
    subst q
    rcases v with (v|⟨q,j⟩)
    · change i.val=0 ∧ owner p=v at h
      exact ⟨congrArg (ring p) (Fin.ext h.1),congrArg Sum.inl h.2.symm⟩
    · change ¬q=p at hv
      change p=q ∧ _ at h
      exact (hv h.1.symm).elim
  · change q=p at hu
    subst q
    rcases v with (v|⟨q,j⟩)
    · exact h.elim
    · change ¬q=p at hv
      change p=q ∧ _ at h
      exact (hv h.1.symm).elim

theorem pin_ring_cycle_length (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (p : P) {m : ℕ} (C : SimpleCycle (pinAttached G owner n hn) m)
    (inside : ∀ i, inPin p (C.vertex i)) : n≤m := by
  classical
  have hRepresent (i : Fin m) : ∃ j, C.vertex i = ring p j := by
    have hi := inside i
    cases he : C.vertex i with
    | inl u => rw [he] at hi; exact hi.elim
    | inr v =>
      obtain ⟨q,w⟩ := v
      rw [he] at hi
      change q=p at hi
      subst q
      cases w with
      | inl j => exact ⟨j,rfl⟩
      | inr z =>
        obtain ⟨j,b⟩ := z
        exact (cycle_cannot_contain_leaf C (pinLeaf p j b) (ring p j.val)
          (fun u h => (pinLeaf_exact_adj G owner n hn p j b u).mp h) i he).elim
  choose f hf using hRepresent
  have hInject : Injective f := by
    intro a b he
    apply C.oneToOne
    rw [hf a,hf b,he]
  have edgeNext (i : Fin m) : ringNext (f i) = f (ringNext i) ∨
      ringPrev (f i) = f (ringNext i) := by
    have he := cycle_next_edge C i
    rw [hf i,hf (ringNext i)] at he
    change p=p ∧ (ringNext (f i) = f (ringNext i) ∨ ringNext (f (ringNext i)) = f i) at he
    rcases he.2 with (h|h)
    · exact Or.inl h
    · exact Or.inr (by rw [←h,ringPrev_next])
  have edgePrev (i : Fin m) : ringNext (f i) = f (ringPrev i) ∨
      ringPrev (f i) = f (ringPrev i) := by
    have he := cycle_prev_edge C i
    rw [hf i,hf (ringPrev i)] at he
    change p=p ∧ (ringNext (f i) = f (ringPrev i) ∨ ringNext (f (ringPrev i)) = f i) at he
    rcases he.2 with (h|h)
    · exact Or.inl h
    · exact Or.inr (by rw [←h,ringPrev_next])
  have hfNext (i : Fin m) : ∃ j, f j = ringNext (f i) := by
    rcases edgeNext i with (h|h)
    · exact ⟨ringNext i,h.symm⟩
    · rcases edgePrev i with (h'|h')
      · exact ⟨ringPrev i,h'.symm⟩
      · exact (ring_neighbors_ne C.length_ge i (hInject (h.symm.trans h'))).elim
  let i : Fin m := ⟨0,lt_of_lt_of_le (by decide) C.length_ge⟩
  have hIt (k : ℕ) : ∃ j, f j = ringNext^[k] (f i) := by
    induction k with
    | zero => exact ⟨i,rfl⟩
    | succ k ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨q,hq⟩ := hfNext j
      refine ⟨q,?_⟩
      rw [Function.iterate_succ_apply',←hj]
      exact hq
  have hSurj : Surjective f := by
    intro a
    obtain ⟨k,hk⟩ := ringNext_reaches (f i) a
    exact hk ▸ hIt k
  simpa using Fintype.card_le_of_surjective f hSurj

theorem pinAttached_preserves_girth (G : SimpleGraph U) (owner : P → U)
    (n : ℕ) (hn : 3≤n) (hG : GirthAtLeast G n) :
    GirthAtLeast (pinAttached G owner n hn) n := by
  classical
  intro m hC
  obtain ⟨C⟩ := hC
  by_cases hPin : ∃ p i, inPin p (C.vertex i)
  · obtain ⟨p,i,hi⟩ := hPin
    refine pin_ring_cycle_length G owner n hn p C (fun j => ?_)
    exact (no_cross_if_single_edge C (inPin p) (ring p ⟨0,by omega⟩) (.inl (owner p))
      (pin_cut G owner n hn p) i j).mp hi
  · have hCore (i : Fin m) : ∃ u, C.vertex i = .inl u := by
      cases he : C.vertex i with
      | inl u => exact ⟨u,rfl⟩
      | inr q =>
        obtain ⟨p,role⟩ := q
        exact (hPin ⟨p,i,by rw [he]; exact rfl⟩).elim
    choose f hf using hCore
    let C' : SimpleCycle G m :=
      { vertex := f
        oneToOne := by
          intro i j he
          apply C.oneToOne
          rw [hf i,hf j,he]
        consecutive := by
          intro i hi
          have he := C.consecutive i hi
          rw [hf,hf] at he
          exact he
        length_ge := C.length_ge
        closing := by
          have he := C.closing
          rw [hf,hf] at he
          exact he }
    exact hG m ⟨C'⟩

end CofiniteGoods
#print axioms CofiniteGoods.pin_ring_cycle_length
#print axioms CofiniteGoods.pinAttached_preserves_girth
