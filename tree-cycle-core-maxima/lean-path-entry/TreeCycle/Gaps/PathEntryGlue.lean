import TreeCycle.Gaps.PathEntryEndpoint

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V X Y J : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
variable [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

structure PivotChart (V X Y : Type*) where
  l : X ↪ V
  r : Y ↪ V
  d : V
  dl : X
  dr : Y
  ld : l dl = d
  rd : r dr = d
  cover : ∀ v, (∃ i, l i = v) ∨ ∃ j, r j = v
  overlap : ∀ i j, l i = r j → i = dl ∧ j = dr

variable (C : PivotChart V X Y)

noncomputable def join (a : X → J) (b : Y → J) : V → J := by
  classical
  exact fun v => if h : ∃ i, C.l i = v then a h.choose
    else b ((C.cover v).resolve_left h).choose

@[simp] theorem join_left (a : X → J) (b : Y → J) (i : X) :
    join C a b (C.l i) = a i := by
  classical
  have h : ∃ j, C.l j = C.l i := ⟨i,rfl⟩
  unfold join
  rw [dif_pos h]
  exact congrArg a (C.l.injective h.choose_spec)

theorem join_right (a : X → J) (b : Y → J) (hab : a C.dl = b C.dr) (j : Y) :
    join C a b (C.r j) = b j := by
  classical
  by_cases h : ∃ i, C.l i = C.r j
  · unfold join
    rw [dif_pos h]
    obtain ⟨hi,hj⟩ := C.overlap _ _ h.choose_spec
    rwa [hi,hj]
  · unfold join
    rw [dif_neg h]
    exact congrArg b (C.r.injective ((C.cover (C.r j)).resolve_left h).choose_spec)

def atLabels {U : Type*} [Fintype U] [DecidableEq U] (d : U) (L : Finset J) :
    Finset (U × J) := Finset.univ.filter (fun x => x.1 = d → x.2 ∈ L)

theorem atLabels_full {U : Type*} [Fintype U] [DecidableEq U] (d : U) :
    atLabels d (Finset.univ : Finset J) = Finset.univ := by simp [atLabels]

theorem atLabels_old {U : Type*} [Fintype U] [DecidableEq U] (d : U) (e : J) :
    atLabels d (Finset.univ.erase e) = oldCoalition d e := by
  ext x
  rcases x with ⟨v,j⟩
  simp [atLabels, oldCoalition, Prod.mk.injEq]

theorem atLabels_team {U : Type*} [Fintype U] [DecidableEq U]
    (d : U) (L : Finset J) (t : U → J) :
    gmembers t ⊆ atLabels d L ↔ t d ∈ L := by
  constructor
  · intro ht
    exact (Finset.mem_filter.mp (ht ((mem_gmembers t (d,t d)).mpr rfl))).2 rfl
  · intro ht x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    have eq := (mem_gmembers t x).mp hx
    have he : t d = x.2 := h ▸ eq
    exact he ▸ ht

theorem in_atLabels_matching {U : Type*} [Fintype U] [DecidableEq U]
    (d : U) (L : Finset J) (P : Finset (U → J)) :
    P ∈ gmatchingsIn (atLabels d L) ↔ GIsMatching P ∧ ∀ t ∈ P, t d ∈ L := by
  classical
  simp [gmatchingsIn, atLabels_team]

private theorem restrict_matching {U : Type*} [Fintype U] [DecidableEq U]
    (ι : U ↪ V) (j : U) (d : V) (hj : ι j = d) (L : Finset J)
    (P : Finset (V → J)) (hP : P ∈ gmatchingsIn (atLabels d L)) :
    (P.image (fun t => t ∘ ι) ∈ gmatchingsIn (atLabels j L)) ∧
    Set.InjOn (fun t : V → J => t ∘ ι) (↑P : Set (V → J)) := by
  classical
  obtain ⟨hm,hLab⟩ := (in_atLabels_matching d L P).mp hP
  refine ⟨(in_atLabels_matching j L _).mpr ⟨?_,?_⟩,?_⟩
  · intro x hx y hy hxy v eq
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact hm t ht u hu (fun h => hxy (congrArg (fun a => a ∘ ι) h)) (ι v) eq
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Function.comp_apply,hj] using hLab t ht
  · intro t ht u hu h
    by_contra hne
    exact hm t ht u hu hne (ι j) (congrFun h j)

/-- The two side values sum to the actual value, with any allowed subset of
shared-sector labels. Needed for both the full market and old market. -/
theorem pivot_values (M : GMarket V J) (ML : GMarket X J) (MR : GMarket Y J)
    (hL : ∀ t, 0 ≤ ML.worth t) (hR : ∀ t, 0 ≤ MR.worth t)
    (hW : ∀ t, M.worth t = ML.worth (t ∘ C.l) + MR.worth (t ∘ C.r)) (L : Finset J) :
    M.v (atLabels C.d L) = ML.v (atLabels C.dl L) + MR.v (atLabels C.dr L) := by
  classical
  apply le_antisymm
  · unfold GMarket.v
    apply Finset.sup'_le
    intro P hP
    obtain ⟨hl, hil⟩ := restrict_matching C.l C.dl C.d C.ld L P hP
    obtain ⟨hr, hir⟩ := restrict_matching C.r C.dr C.d C.rd L P hP
    simp_rw [hW]
    rw [Finset.sum_add_distrib, ← Finset.sum_image hil, ← Finset.sum_image hir]
    exact add_le_add (Finset.le_sup' (fun P => ∑ t ∈ P, ML.worth t) hl)
      (Finset.le_sup' (fun P => ∑ t ∈ P, MR.worth t) hr)
  · obtain ⟨PL,hl,_,hLimg,hLval⟩ := exists_saturated_value ML hL C.dl L
    obtain ⟨PR,hr,_,hRimg,hRval⟩ := exists_saturated_value MR hR C.dr L
    obtain ⟨hlm,_⟩ := (in_atLabels_matching C.dl L PL).mp hl
    obtain ⟨hrm,_⟩ := (in_atLabels_matching C.dr L PR).mp hr
    obtain ⟨π, hπ, hπL⟩ := matching_index_permutations PL hlm C.dl
    obtain ⟨ρ, hρ, hρR⟩ := matching_index_permutations PR hrm C.dr
    let a : J → X → J := fun j i => π i j
    let b : J → Y → J := fun j i => ρ i j
    let team : J → V → J := fun j => join C (a j) (b j)
    have hl' (j) : (team j) ∘ C.l = a j := funext (join_left C _ _)
    have hr' (j) : (team j) ∘ C.r = b j := funext (join_right C _ _ ((hπ j).trans (hρ j).symm))
    have hd (j) : team j C.d = j := by rw [← C.ld]; exact (join_left C _ _ C.dl).trans (hπ j)
    have hi : Function.Injective team := fun s t eq => by simpa only [hd] using congrFun eq C.d
    have hAi : Function.Injective a := fun s t eq => (π C.dl).injective (congrFun eq C.dl)
    have hBi : Function.Injective b := fun s t eq => (ρ C.dr).injective (congrFun eq C.dr)
    have hAs : L.image a = PL := by
      rw [← hLimg, Finset.image_image]
      calc
        _ = PL.image id := Finset.image_congr (fun t ht => funext (hπL t ht))
        _ = _ := Finset.image_id
    have hBs : L.image b = PR := by
      rw [← hRimg, Finset.image_image]
      calc
        _ = PR.image id := Finset.image_congr (fun t ht => funext (hρR t ht))
        _ = _ := Finset.image_id
    let P := L.image team
    have hm : GIsMatching P := by
      intro t ht u hu hne v eq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
      apply hne
      rcases C.cover v with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact congrArg team ((π i).injective (by simpa only [team, join_left] using eq))
      · apply congrArg team
        exact (ρ i).injective (show b j i = b k i by
          rw [← hr', ← hr']
          exact eq)
    have hP : P ∈ gmatchingsIn (atLabels C.d L) := by
      refine (in_atLabels_matching C.d L P).mpr ⟨hm,fun t ht => ?_⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      rwa [hd]
    have hw := Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t) hP
    have hval : (∑ t ∈ P, M.worth t) = ML.v (atLabels C.dl L) + MR.v (atLabels C.dr L) := by
      rw [Finset.sum_image hi.injOn]
      simp only [hW, hl', hr', Finset.sum_add_distrib]
      rw [← Finset.sum_image hAi.injOn, ← Finset.sum_image hBi.injOn, hAs, hBs, hLval, hRval]
      rfl
    simpa only [hval, GMarket.v] using hw

/-- Disjoint nonpivot coordinates give an exact partition of the original
player sum. The pivot coordinate is counted once. -/
theorem pivot_sum (f : V → ℝ) :
    (∑ v, f v) = (∑ i ∈ Finset.univ.erase C.dl, f (C.l i)) +
      (∑ j ∈ Finset.univ.erase C.dr, f (C.r j)) + f C.d := by
  classical
  let L : Finset V := (Finset.univ.erase C.dl).map C.l
  let R : Finset V := (Finset.univ.erase C.dr).map C.r
  have hunion : L ∪ R = Finset.univ.erase C.d := by
    ext v
    simp only [L,R, Finset.mem_union, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩) eq
      · exact hi (C.l.injective (eq.trans C.ld.symm))
      · exact hj (C.r.injective (eq.trans C.rd.symm))
    · intro hv
      rcases C.cover v with ⟨i,hi⟩|⟨j,hj⟩
      · exact Or.inl ⟨i, fun eq => hv (hi.symm.trans (eq ▸ C.ld)), hi⟩
      · exact Or.inr ⟨j, fun eq => hv (hj.symm.trans (eq ▸ C.rd)), hj⟩
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hl hr
    obtain ⟨i,hi,hil⟩ := Finset.mem_map.mp hl
    obtain ⟨j,_,hjr⟩ := Finset.mem_map.mp hr
    exact (Finset.mem_erase.mp hi).1 (C.overlap i j (hil.trans hjr.symm)).1
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ C.d)
  rw [← hunion, Finset.sum_union hdis, Finset.sum_map, Finset.sum_map] at h
  exact h.symm

/-- Join payoffs by addition at the shared player and by identity elsewhere. -/
noncomputable def joinPay (a : X × J → ℝ) (b : Y × J → ℝ) (x : V × J) : ℝ := by
  classical
  exact if x.1 = C.d then a (C.dl,x.2) + b (C.dr,x.2)
    else join C (fun i => a (i,x.2)) (fun j => b (j,x.2)) x.1

theorem joinPay_center (a : X × J → ℝ) (b : Y × J → ℝ) (j : J) :
    joinPay C a b (C.d,j) = a (C.dl,j) + b (C.dr,j) := by simp [joinPay]

theorem joinPay_left (a : X × J → ℝ) (b : Y × J → ℝ) {i : X} (hi : i ≠ C.dl) (j : J) :
    joinPay C a b (C.l i,j) = a (i,j) := by
  have ne : C.l i ≠ C.d := fun eq => hi (C.l.injective (eq.trans C.ld.symm))
  simp only [joinPay, ne, if_false]
  classical
  have h : ∃ k, C.l k = C.l i := ⟨i,rfl⟩
  unfold join
  rw [dif_pos h]
  exact congrArg (fun k => a (k,j)) (C.l.injective h.choose_spec)

theorem joinPay_right (a : X × J → ℝ) (b : Y × J → ℝ) {i : Y} (hi : i ≠ C.dr) (j : J) :
    joinPay C a b (C.r i,j) = b (i,j) := by
  classical
  have ne : C.r i ≠ C.d := fun eq => hi (C.r.injective (eq.trans C.rd.symm))
  have noLeft : ¬ ∃ k, C.l k = C.r i := fun ⟨k,hk⟩ => hi (C.overlap k i hk).2
  simp only [joinPay, ne, if_false, join, dif_neg noLeft]
  exact congrArg (fun z => b (z,j)) (C.r.injective ((C.cover (C.r i)).resolve_left noLeft).choose_spec)

theorem gpay_joinPay (a : X × J → ℝ) (b : Y × J → ℝ) (t : V → J) :
    gpay (joinPay C a b) t = gpay a (t ∘ C.l) + gpay b (t ∘ C.r) := by
  classical
  unfold gpay
  rw [pivot_sum C]
  have hl : (∑ i ∈ Finset.univ.erase C.dl, joinPay C a b (C.l i,t (C.l i))) =
      ∑ i ∈ Finset.univ.erase C.dl, a (i,t (C.l i)) :=
    Finset.sum_congr rfl (fun i hi => joinPay_left C a b (Finset.mem_erase.mp hi).1 _)
  have hr : (∑ i ∈ Finset.univ.erase C.dr, joinPay C a b (C.r i,t (C.r i))) =
      ∑ i ∈ Finset.univ.erase C.dr, b (i,t (C.r i)) :=
    Finset.sum_congr rfl (fun i hi => joinPay_right C a b (Finset.mem_erase.mp hi).1 _)
  rw [hl,hr,joinPay_center]
  have hL := Finset.sum_erase_add Finset.univ (fun i : X => a (i,t (C.l i))) (Finset.mem_univ C.dl)
  have hR := Finset.sum_erase_add Finset.univ (fun i : Y => b (i,t (C.r i))) (Finset.mem_univ C.dr)
  rw [C.ld] at hL
  rw [C.rd] at hR
  simp only [Function.comp_apply]
  linarith

theorem joinPay_total (a : X × J → ℝ) (b : Y × J → ℝ) :
    (∑ x, joinPay C a b x) = (∑ x, a x) + ∑ x, b x := by
  classical
  simp only [Fintype.sum_prod_type]
  have h (j : J) : (∑ v, joinPay C a b (v,j)) = (∑ i, a (i,j)) + ∑ i, b (i,j) :=
    gpay_joinPay C a b (fun _ => j)
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  simp only [h, Finset.sum_add_distrib]

theorem joinPay_old_total (a : X × J → ℝ) (b : Y × J → ℝ) (e : J) :
    (∑ x ∈ oldCoalition C.d e, joinPay C a b x) =
      (∑ x ∈ oldCoalition C.dl e, a x) + ∑ x ∈ oldCoalition C.dr e, b x := by
  classical
  have h := joinPay_total C a b
  have hp := Finset.sum_erase_add Finset.univ (joinPay C a b) (Finset.mem_univ (C.d,e))
  have hL := Finset.sum_erase_add Finset.univ a (Finset.mem_univ (C.dl,e))
  have hR := Finset.sum_erase_add Finset.univ b (Finset.mem_univ (C.dr,e))
  rw [joinPay_center] at hp
  unfold oldCoalition
  linarith

end TriMarket.Gaps.PathEntry
