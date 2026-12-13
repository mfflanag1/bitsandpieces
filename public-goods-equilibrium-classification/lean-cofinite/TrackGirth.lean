import Tracks
import CycleOps
import Runs

namespace CofiniteGoods
open Function
open scoped Classical
variable {C A : Type*} [Fintype C]

section
variable (formula : C → Fin 3 → A) (g : ℕ) (hg : 0<g)
local notation "H" => trackGraph formula g hg
local notation "e" => toTracks formula g hg
local notation "D" => TrackPadding formula g
local notation "L" => trackLength C g
variable {m : ℕ}

def trackVisited (K : SimpleCycle (coreGraph H) m) (a : A) (k : ℕ) : Prop :=
  ∃ i : Fin m, ∃ w : Wires C D, K.vertex i = .inl w ∧ e w = (a, (e w).2) ∧ (e w).2.val = k

theorem visited_bound (K : SimpleCycle (coreGraph H) m) (a : A) (k : ℕ)
    (hk : trackVisited formula g hg K a k) : k<L := by
  obtain ⟨i,w,hi,he,hk⟩ := hk
  exact hk ▸ (e w).2.isLt

theorem edge_seeds_run (K : SimpleCycle (coreGraph H) m) {i j : Fin m} {w u : Wires C D}
    (hi : K.vertex i = .inl w) (hj : K.vertex j = .inl u) (hwu : (H).Adj w u) :
    ∃ a k, trackVisited formula g hg K a k ∧ trackVisited formula g hg K a (k+1) := by
  change (e w).1 = (e u).1 ∧ ((e w).2.val+1=(e u).2.val ∨ (e u).2.val+1=(e w).2.val) at hwu
  rcases hwu with ⟨he,hl|hl⟩
  · exact ⟨(e w).1,(e w).2.val,⟨i,w,hi,rfl,rfl⟩,⟨j,u,hj,Prod.ext he.symm rfl,hl.symm⟩⟩
  · exact ⟨(e u).1,(e u).2.val,⟨j,u,hj,rfl,rfl⟩,⟨i,w,hi,Prod.ext he rfl,hl.symm⟩⟩

theorem touches_unique {D' : Type*} {w : Wires C D'} {a b : C × Fin 5} (ha : touches w a) (hb : touches w b) :
    a=b := by
  rcases w with (⟨c,t,i⟩|u)
  · exact ha.trans hb.symm
  · exact ha.elim

theorem local_clause_one_other (i j k : Fin 5) (hi : i≠1)
    (hj : localClauseEdge i j) (hk : localClauseEdge i k) : j=k := by
  unfold localClauseEdge at hj hk
  grind

theorem cycle_has_track_run (K : SimpleCycle (coreGraph H) m) :
    ∃ a k, trackVisited formula g hg K a k ∧ trackVisited formula g hg K a (k+1) := by
  by_contra hNo
  have hNoEdge {i j : Fin m} {w u : Wires C D}
      (hi : K.vertex i = .inl w) (hj : K.vertex j = .inl u) : ¬(H).Adj w u :=
    fun he => hNo (edge_seeds_run formula g hg K hi hj he)
  have hNoWire (i : Fin m) (w : Wires C D) (hi : K.vertex i = .inl w) : False := by
    have hb := cycle_prev_edge K i
    have ha := cycle_next_edge K i
    rw [hi] at hb ha
    cases hB : K.vertex (ringPrev i) with
    | inl b => rw [hB] at hb; exact hNoEdge hi hB hb
    | inr b =>
      cases hA : K.vertex (ringNext i) with
      | inl a => rw [hA] at ha; exact hNoEdge hi hA ha
      | inr a =>
        have he := touches_unique (hB ▸ hb) (hA ▸ ha)
        exact ring_neighbors_ne K.length_ge i
          (K.oneToOne (hA.trans ((congrArg Sum.inr he.symm).trans hB.symm)))
  have hAll (i : Fin m) : ∃ u : C × Fin 5, K.vertex i = .inr u := by
    cases hi : K.vertex i with
    | inl w => exact (hNoWire i w hi).elim
    | inr u => exact ⟨u,rfl⟩
  have hOnes (i : Fin m) (u : C × Fin 5) (hi : K.vertex i = .inr u) : u.2=1 := by
    by_contra hNe
    obtain ⟨b,hb⟩ := hAll (ringPrev i)
    obtain ⟨a,ha⟩ := hAll (ringNext i)
    have hB := cycle_prev_edge K i
    have hA := cycle_next_edge K i
    rw [hi,hb] at hB
    rw [hi,ha] at hA
    change u.1=b.1 ∧ localClauseEdge u.2 b.2 at hB
    change u.1=a.1 ∧ localClauseEdge u.2 a.2 at hA
    have he : b=a := Prod.ext (hB.1.symm.trans hA.1)
      (local_clause_one_other _ _ _ hNe hB.2 hA.2)
    exact ring_neighbors_ne K.length_ge i
      (K.oneToOne (ha.trans ((congrArg Sum.inr he.symm).trans hb.symm)))
  let i : Fin m := ⟨0,lt_of_lt_of_le (by decide) K.length_ge⟩
  obtain ⟨b,hb⟩ := hAll i
  obtain ⟨a,ha⟩ := hAll (ringNext i)
  have he := cycle_next_edge K i
  rw [hb,ha] at he
  have he' : localClauseEdge (1:Fin 5) 1 := by
    have hh : localClauseEdge b.2 a.2 := he.2
    rwa [hOnes i b hb,hOnes (ringNext i) a ha] at hh
  unfold localClauseEdge at he'
  grind

theorem padded_wire_touches_false (q : D) (v : C × Fin 5) :
    ¬ touches (Sum.inr q : Wires C D) v := not_false

theorem extremal_wire_marked (K : SimpleCycle (coreGraph H) m) (a : A) (k : ℕ)
    (h : trackVisited formula g hg K a k)
    (hext : (∀ j, j+1=k → ¬trackVisited formula g hg K a j) ∨
      ¬ trackVisited formula g hg K a (k+1)) :
    ∃ q : Occ C, (trackMarker formula g q).1 = a ∧ (trackMarker formula g q).2.val = k := by
  obtain ⟨i,w,hi,hRow,hPos⟩ := h
  cases hw : w with
  | inl q =>
    obtain ⟨c,b,j⟩ := q
    have hh : e w = trackMarker formula g (c,b,j) := hw ▸ rfl
    exact ⟨(c,b,j), (congrArg Prod.fst hh).symm.trans (congrArg Prod.fst hRow), hh ▸ hPos⟩
  | inr v =>
    exfalso
    have near (j : Fin m) (hj : (coreGraph H).Adj (K.vertex i) (K.vertex j)) :
        ∃ u : Wires C D, K.vertex j = .inl u ∧ (e u).1=a ∧
          ((e u).2.val+1=k ∨ k+1=(e u).2.val) := by
      rw [hi,hw] at hj
      cases hJ : K.vertex j with
      | inl u =>
        rw [hJ] at hj
        change (H).Adj (.inr v) u at hj
        have hp := hj.2
        have hr := hj.1
        rw [←hw] at hp hr
        change (e w).2.val+1=(e u).2.val ∨ (e u).2.val+1=(e w).2.val at hp
        rw [hPos] at hp
        exact ⟨u,rfl,hr.symm.trans (congrArg Prod.fst hRow),hp.symm⟩
      | inr u => rw [hJ] at hj; exact (padded_wire_touches_false formula g v u hj).elim
    obtain ⟨u,hu,hU,hNearU⟩ := near (ringPrev i) (cycle_prev_edge K i)
    obtain ⟨v,hv,hV,hNearV⟩ := near (ringNext i) (cycle_next_edge K i)
    have ex (j : Fin m) (w' : Wires C D) (hW : K.vertex j = .inl w') (hR : (e w').1=a) :
        trackVisited formula g hg K a (e w').2.val := ⟨j,w',hW,Prod.ext hR rfl,rfl⟩
    have hPosEq : (e u).2.val=(e v).2.val := by
      rcases hext with (hl|hr)
      · rcases hNearU with (hU'|hU')
        · exact (hl _ hU' (ex _ _ hu hU)).elim
        · rcases hNearV with (hV'|hV')
          · exact (hl _ hV' (ex _ _ hv hV)).elim
          · omega
      · rcases hNearU with (hU'|hU')
        · rcases hNearV with (hV'|hV')
          · omega
          · exact (hr (hV'.symm ▸ ex _ _ hv hV)).elim
        · exact (hr (hU'.symm ▸ ex _ _ hu hU)).elim
    have he : u=v := (e).injective (Prod.ext (hU.trans hV.symm) (Fin.ext hPosEq))
    exact ring_neighbors_ne K.length_ge i
      (K.oneToOne (hv.trans ((congrArg Sum.inl he.symm).trans hu.symm)))

theorem core_tracks_high_girth :
    GirthAtLeast (coreGraph H) g := by
  classical
  intro m h
  obtain ⟨K⟩ := h
  obtain ⟨a,j,hj,hj'⟩ := cycle_has_track_run formula g hg K
  obtain ⟨l,k,hk,hRun,hLeft,hRight⟩ :=
    maximal_adjacent_run (trackVisited formula g hg K a) L
      (visited_bound formula g hg K a) ⟨j,hj,hj'⟩
  have hL := hRun 0 (by omega)
  have hR := hRun (k-1) (by omega)
  have hLeftV : trackVisited formula g hg K a l := by simpa using hL
  have hRightN : ¬trackVisited formula g hg K a (l+(k-1)+1) := by
    have he : l+(k-1)+1=l+k := by omega
    simpa only [he] using hRight
  obtain ⟨q,hqA,hqL⟩ := extremal_wire_marked formula g hg K a l hLeftV (Or.inl hLeft)
  obtain ⟨r,hrA,hrL⟩ := extremal_wire_marked formula g hg K a (l+(k-1)) hR (Or.inr hRightN)
  have hGap : g≤k := by
    let u := (Fintype.equivFin (Occ C) q).val
    let v := (Fintype.equivFin (Occ C) r).val
    change g*u=l at hqL
    change g*v=l+(k-1) at hrL
    have hUV : u<v := by
      by_contra hn
      have hmul : g*v≤g*u := Nat.mul_le_mul_left _ (by omega)
      omega
    have hMul : g*(u+1)≤g*v := Nat.mul_le_mul_left _ hUV
    rw [Nat.mul_add,Nat.mul_one] at hMul
    omega
  have paths (t : Fin k) : ∃ i : Fin m, ∃ w : Wires C D, K.vertex i=.inl w ∧ (e w).2.val=l+t.val := by
    obtain ⟨i,w,hi,_,he⟩ := hRun t.val t.isLt
    exact ⟨i,w,hi,he⟩
  choose f w hf hw using paths
  have hI : Injective f := by
    intro i j hi
    apply Fin.ext
    have he : w i=w j := Sum.inl.inj ((hf i).symm.trans ((congrArg K.vertex hi).trans (hf j)))
    have hEq := congrArg (fun z => (e z).2.val) he
    rw [hw,hw] at hEq
    omega
  exact hGap.trans (by simpa using Fintype.card_le_of_injective f hI)

end
end CofiniteGoods
#print axioms CofiniteGoods.core_tracks_high_girth
