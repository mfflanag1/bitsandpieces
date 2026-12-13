import Wiring

namespace CofiniteGoods
open Function
open scoped Classical

variable {C A : Type*} [Fintype C]

abbrev Occ (C : Type*) := C × Bool × Fin 3

def trackLength (C : Type*) [Fintype C] (g : ℕ) : ℕ := g * (Fintype.card (Occ C)+1) + 1

noncomputable def trackMarker (formula : C → Fin 3 → A) (g : ℕ) (q : Occ C) :
    A × Fin (trackLength C g) :=
  (formula q.1 q.2.2,⟨g*(Fintype.equivFin (Occ C) q).val,by
    unfold trackLength
    have hh := (Fintype.equivFin (Occ C) q).isLt
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left g (show _ ≤ Fintype.card (Occ C)+1 by omega))⟩)

theorem trackMarker_injective (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g) :
    Injective (trackMarker formula g) := by
  intro q r he
  have h : g*(Fintype.equivFin (Occ C) q).val = g*(Fintype.equivFin (Occ C) r).val :=
    congrArg (fun x => x.2.val) he
  exact (Fintype.equivFin (Occ C)).injective (Fin.ext (Nat.eq_of_mul_eq_mul_left hg h))

def TrackPadding (formula : C → Fin 3 → A) (g : ℕ) :=
  {z : A × Fin (trackLength C g) // z ∉ Set.range (trackMarker formula g)}

noncomputable instance [Fintype A] (formula : C → Fin 3 → A) (g : ℕ) :
    Fintype (TrackPadding formula g) := by
  unfold TrackPadding
  classical
  infer_instance

noncomputable def toTracks (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g) :
    Wires C (TrackPadding formula g) ≃ (A × Fin (trackLength C g)) :=
  (Equiv.sumCongr (Equiv.ofInjective _ (trackMarker_injective formula g hg)) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun z => z ∈ Set.range (trackMarker formula g)))

theorem toTracks_port (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g) (c : C) (b : Bool) (i : Fin 3) :
    toTracks formula g hg (port c b i) = trackMarker formula g (c,b,i) := rfl

def linearAdj {L : ℕ} (u v : A × Fin L) : Prop :=
  u.1=v.1 ∧ (u.2.val+1=v.2.val ∨ v.2.val+1=u.2.val)

def trackGraph (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g) :
    SimpleGraph (Wires C (TrackPadding formula g)) where
  Adj := fun w u => linearAdj (toTracks formula g hg w) (toTracks formula g hg u)
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := by
    rintro w ⟨_,hw⟩
    omega

noncomputable def wireVar (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
    (w : Wires C (TrackPadding formula g)) : A := (toTracks formula g hg w).1

theorem track_same_var (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
    {w u : Wires C (TrackPadding formula g)} (he : (trackGraph formula g hg).Adj w u) :
    wireVar formula g hg w = wireVar formula g hg u := he.1

theorem track_port_var (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
    (c : C) (b : Bool) (i : Fin 3) : wireVar formula g hg (port c b i) = formula c i := rfl

theorem reflTrans_reverse {X : Type*} {R : X → X → Prop}
    (sym : ∀ {a b}, R a b → R b a) {a b : X} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (sym he)).trans ih

theorem reflTrans_map {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} (f : X → Y)
    (mapEdge : ∀ {a b}, R a b → S (f a) (f b)) {a b : X} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (mapEdge he)

theorem line_adj_connected (L : ℕ) (a : A) (i j : Fin L) :
    Relation.ReflTransGen (linearAdj (A := A)) (a,i) (a,j) := by
  have hLe (i j : ℕ) (hi : i<L) (hj : j<L) (h : i≤j) :
      Relation.ReflTransGen (linearAdj (A := A)) (a,⟨i,hi⟩) (a,⟨j,hj⟩) := by
    induction j with
    | zero =>
      have he : i=0 := by omega
      subst i
      exact .refl
    | succ j ih =>
      by_cases he : i=j+1
      · subst i; exact .refl
      · exact (ih (by omega) (by omega)).tail ⟨rfl,Or.inl rfl⟩
  by_cases h : i.val≤j.val
  · exact hLe _ _ i.isLt j.isLt h
  · have hr := hLe _ _ j.isLt i.isLt (by omega)
    exact reflTrans_reverse (fun he => ⟨he.1.symm,he.2.symm⟩) hr

theorem track_fiber_connected (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
    (w u : Wires C (TrackPadding formula g)) (he : wireVar formula g hg w = wireVar formula g hg u) :
    Relation.ReflTransGen (trackGraph formula g hg).Adj w u := by
  let e := toTracks formula g hg
  have e1 : e w = ((e w).1,(e w).2) := rfl
  have e2 : e u = ((e w).1,(e u).2) := Prod.ext he.symm rfl
  have h : Relation.ReflTransGen linearAdj (e w) (e u) := by
    rw [e1,e2]
    exact line_adj_connected _ _ _ _
  have h' : Relation.ReflTransGen (trackGraph formula g hg).Adj (e.symm (e w)) (e.symm (e u)) := by
    apply reflTrans_map e.symm (R := linearAdj) _ h
    intro a b hab
    change linearAdj (e (e.symm a)) (e (e.symm b))
    simpa using hab
  simpa using h'

theorem trackLength_ge_two (g : ℕ) (hg : 0<g) : 2 ≤ trackLength C g := by
  unfold trackLength
  have hm : g ≤ g*(Fintype.card (Occ C)+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem track_nonempty (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g) (w : Wires C (TrackPadding formula g)) :
    ∃ u, (trackGraph formula g hg).Adj w u := by
  let e := toTracks formula g hg
  let i := (e w).2
  have hl := trackLength_ge_two (C := C) g hg
  have hi := i.isLt
  by_cases h : i.val+1<trackLength C g
  · refine ⟨e.symm ((e w).1,⟨i.val+1,h⟩),?_⟩
    change linearAdj (e w) (e (e.symm _))
    simp only [Equiv.apply_symm_apply,linearAdj]
    exact ⟨True.intro,Or.inl rfl⟩
  · refine ⟨e.symm ((e w).1,⟨i.val-1,by omega⟩),?_⟩
    change linearAdj (e w) (e (e.symm _))
    simp only [Equiv.apply_symm_apply,linearAdj]
    exact ⟨True.intro,Or.inr (by change i.val-1+1=i.val; omega)⟩

theorem track_degree [Fintype A] (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
    (x : Wires C (TrackPadding formula g) → Bool) (w : Wires C (TrackPadding formula g)) :
    count (trackGraph formula g hg) x w ≤ 2 := by
  classical
  let e := toTracks formula g hg
  let S := activeNeighbors (trackGraph formula g hg) x w
  let i := (e w).2.val
  have hMaps : Set.MapsTo (fun u : Wires C (TrackPadding formula g) => (e u).2.val) S
      (↑({i+1,i-1} : Finset ℕ) : Set ℕ) := by
    intro u hu
    have he := (Finset.mem_filter.mp hu).2.1
    apply Finset.mem_insert.mpr
    change (e w).1 = (e u).1 ∧ (i+1=(e u).2.val ∨ (e u).2.val+1=i) at he
    rcases he.2 with (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (Finset.mem_singleton.mpr (by change (e u).2.val=i-1; omega))
  have hInj : Set.InjOn (fun u : Wires C (TrackPadding formula g) => (e u).2.val) S := by
    intro u hu v hv he
    apply e.injective
    have h1 := ((Finset.mem_filter.mp hu).2.1).1
    have h2 := ((Finset.mem_filter.mp hv).2.1).1
    exact Prod.ext (h1.symm.trans h2) (Fin.ext he)
  exact (Finset.card_le_card_of_injOn _ hMaps hInj).trans Finset.card_le_two

end CofiniteGoods
#print axioms CofiniteGoods.track_fiber_connected
#print axioms CofiniteGoods.track_degree
