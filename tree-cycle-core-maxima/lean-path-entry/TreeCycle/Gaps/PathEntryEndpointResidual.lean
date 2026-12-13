import TreeCycle.Gaps.PathEntryPrelim

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def replaceAt (d : V) (t : V → J) (b : J) : V → J := fun v => if v = d then b else t v

@[simp] theorem replaceAt_self (d : V) (t : V → J) : replaceAt d t (t d) = t := by
  funext v
  by_cases hv : v = d
  · subst v; simp [replaceAt]
  · simp [replaceAt, hv]

def keepOutside (d : V) (z : V × J → ℝ) (x : V × J) : ℝ :=
  if x.1 = d then 0 else z x

def oldCoalition (d : V) (e : J) : Finset (V × J) :=
  Finset.univ.erase (d,e)

theorem oldCoalition_team (d : V) (e : J) (t : V → J) :
    gmembers t ⊆ oldCoalition d e ↔ t d ≠ e := by
  classical
  have h : (d,e) ∈ gmembers t ↔ t d = e := mem_gmembers t (d,e)
  constructor
  · intro ht hte
    exact (Finset.mem_erase.mp (ht (h.mpr hte))).1 rfl
  · intro ht x hx
    exact Finset.mem_erase.mpr ⟨fun eq => ht (h.mp (eq ▸ hx)), Finset.mem_univ _⟩

theorem old_optimal_saturates (M : GMarket V J) (hn : ∀ t, 0 ≤ M.worth t) (d : V) (e : J) :
    ∃ P ∈ gmatchingsIn (oldCoalition d e),
      P.image (fun t => t d) = Finset.univ.erase e ∧
      (∑ t ∈ P, M.worth t) = M.v (oldCoalition d e) := by
  classical
  have heq : Finset.univ.filter (fun x : V × J =>
      x.1 = d → x.2 ∈ (Finset.univ : Finset J).erase e) = oldCoalition d e := by
    ext x
    rcases x with ⟨v,j⟩
    simp [oldCoalition, Prod.mk.injEq]
  have hs := exists_saturated_value M hn d (Finset.univ.erase e)
  dsimp only at hs
  rw [heq] at hs
  obtain ⟨P,hP,_,himg,hw⟩ := hs
  exact ⟨P,hP,himg,hw⟩

theorem outside_pay_decomp (d : V) (z : V × J → ℝ) (t : V → J) :
    gpay z t = gpay (keepOutside d z) t + z (d,t d) := by
  classical
  have hd := Finset.sum_erase_add Finset.univ (fun i => z (i,t i)) (Finset.mem_univ d)
  have hg : gpay (keepOutside d z) t = ∑ i ∈ Finset.univ.erase d, z (i,t i) := by
    unfold gpay keepOutside
    have hu := Finset.sum_erase_add Finset.univ (fun i => if i = d then 0 else z (i,t i)) (Finset.mem_univ d)
    rw [if_pos rfl, add_zero] at hu
    rw [← hu]
    exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
  rw [hg, hd]
  rfl

theorem outside_replace (d : V) (z : V × J → ℝ) (t : V → J) (b : J) :
    gpay (keepOutside d z) (replaceAt d t b) = gpay (keepOutside d z) t := by
  unfold gpay
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = d <;> simp [keepOutside, replaceAt, hv]

private theorem coveredTeam_member (P : Finset (V → J)) (S : Finset (V × J))
    (hP : P ∈ gmatchingsIn S) {t : V → J} (ht : t ∈ P) : gmembers t ⊆ S := by
  classical
  exact (Finset.mem_filter.mp hP).2.2 t ht

private theorem allTeams_feasible (P : Finset (V → J)) (hP : GIsMatching P) :
    P ∈ gmatchingsIn (Finset.univ : Finset (V × J)) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hP,
    fun _ _ => Finset.subset_univ _⟩

/-- The difficult residual maximum of end-sector entry. The only structural
condition is that a team's worth separates into prefix plus its last pair.
The candidate potential is the maximum prefix residual with a fixed final
prefix label, taken over all teams. -/
theorem endpoint_residual (M : GMarket V J) (d c : V) (hcd : c ≠ d) (e : J)
    (A : J → J → ℝ) (W : (V → J) → ℝ)
    (hA : ∀ a b, 0 ≤ A a b) (hW : ∀ t, 0 ≤ W t)
    (hsep : ∀ t, M.worth t = W t + A (t c) (t d))
    (hinv : ∀ t b, W (replaceAt d t b) = W t)
    (z : V × J → ℝ) (hz : TeamCore M (oldCoalition d e) z) :
    let off := keepOutside d z
    let Δ := M.v Finset.univ - M.v (oldCoalition d e)
    let s := fun t => M.worth t - gpay off t - gpay (lump (d,e) Δ) t
    (∀ P ∈ gmatchingsIn Finset.univ, (∑ t ∈ P, s t) ≤ M.v univ - (∑ x, off x) - Δ) ∧
    ∃ P ∈ gmatchingsIn (oldCoalition d e),
      (∑ t ∈ P, s t) = M.v univ - (∑ x, off x) - Δ := by
  classical
  dsimp only
  let S := oldCoalition d e
  let off := keepOutside d z
  let Δ := M.v Finset.univ - M.v S
  let r := fun t => M.worth t - gpay off t
  let s := fun t => r t - gpay (lump (d,e) Δ) t
  change (∀ P ∈ gmatchingsIn Finset.univ, (∑ t ∈ P, s t) ≤ M.v univ - (∑ x, off x) - Δ) ∧
    ∃ P ∈ gmatchingsIn S, (∑ t ∈ P, s t) = M.v univ - (∑ x, off x) - Δ
  have hnn (t) : 0 ≤ M.worth t := hsep t ▸ add_nonneg (hW t) (hA (t c) (t d))
  obtain ⟨Q,hQ,hq,hv⟩ := old_optimal_saturates M hnn d e
  have hqm : GIsMatching Q := (Finset.mem_filter.mp hQ).2.1
  obtain ⟨tight, omitted⟩ := optimal_matching_tight M S z hz Q hQ hv
  have hoff0 : ∀ x, 0 ≤ off x := by
    intro x
    by_cases hx : x.1 = d
    · simp [off, keepOutside, hx]
    · have hmem : x ∈ S := Finset.mem_erase.mpr ⟨fun eq => hx (congrArg Prod.fst eq), Finset.mem_univ _⟩
      simpa [off, keepOutside, hx] using hz.1 x hmem
  have hout (x) (hx : x ∉ Q.biUnion gmembers) : off x = 0 := by
    by_cases hd : x.1 = d
    · simp [off, keepOutside, hd]
    · have hm : x ∈ S := Finset.mem_erase.mpr ⟨fun eq => hd (congrArg Prod.fst eq), Finset.mem_univ _⟩
      simp [off, keepOutside, hd, omitted x hm hx]
  have hoffEq : (∑ t ∈ Q, gpay off t) = ∑ x, off x := by
    rw [← (gm_sum_biUnion off).2 Q hqm]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ h => hout x h)
  have hqOld (t) (ht : t ∈ Q) : t d ≠ e :=
    (oldCoalition_team d e t).mp (coveredTeam_member Q S hQ ht)
  have hqtight (t) (ht : t ∈ Q) : r t = z (d,t d) := by
    have hh := outside_pay_decomp d z t
    dsimp [r,off]
    linarith [tight t ht]
  let ω := fun t => W t - gpay off t
  have hr (t) : r t = ω t + A (t c) (t d) := by dsimp [r,ω]; rw [hsep]; ring
  have hωInv (t b) : ω (replaceAt d t b) = ω t := by
    dsimp [ω,off]; rw [hinv, outside_replace]
  have hOldCover (t) (ht : t d ≠ e) : r t ≤ z (d,t d) := by
    have hwt := hz.2.1 t ((oldCoalition_team d e t).mpr ht)
    dsimp [r,off]
    linarith [outside_pay_decomp d z t]
  obtain ⟨π,hπ,hChart⟩ := matching_index_permutations Q hqm d
  let tcan : J → V → J := fun a v => π v a
  let row := (π c).symm
  have hrow (a) : row (tcan a c) = a := (π c).symm_apply_apply a
  have hcan_d (a) : tcan a d = a := hπ a
  have hcan_old (a) (ha : a ≠ e) : tcan a ∈ Q := by
    have hm : a ∈ Q.image (fun t => t d) := by rw [hq]; simp [ha]
    obtain ⟨t,ht,heq⟩ := Finset.mem_image.mp hm
    have eq : tcan a = t := funext (fun v => heq ▸ hChart t ht v)
    exact eq.symm ▸ ht
  have hUnchosen (i : V) : (i,tcan e i) ∉ Q.biUnion gmembers := by
    intro hh
    obtain ⟨t,ht,hi⟩ := Finset.mem_biUnion.mp hh
    have eq : t i = tcan e i := (mem_gmembers t _).mp hi
    have hi' : π i (t d) = π i e := (hChart t ht i).trans eq
    exact hqOld t ht ((π i).injective hi')
  have hω0 : 0 ≤ ω (tcan e) := by
    have hpay : gpay off (tcan e) = 0 :=
      Finset.sum_eq_zero (fun i _ => hout (i,tcan e i) (hUnchosen i))
    dsimp [ω]
    rw [hpay, sub_zero]
    exact hW (tcan e)
  let choices := fun a : J => Finset.univ.filter (fun t : V → J => row (t c) = a)
  have hch (a) : tcan a ∈ choices a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow a⟩
  let B := fun a => (choices a).sup' ⟨tcan a, hch a⟩ ω
  let g := fun a b => B a + A (π c a) b
  let h := B e
  let loss := fun a => B a - ω (tcan a)
  have hdomω (t) : ω t ≤ B (row (t c)) := by
    have hm : t ∈ choices (row (t c)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    exact Finset.le_sup' ω hm
  have gupper (a b) (hb : b ≠ e) : g a b ≤ z (d,b) := by
    obtain ⟨t,ht,htMax⟩ := Finset.exists_mem_eq_sup' ⟨tcan a, hch a⟩ ω
    have htr : row (t c) = a := (Finset.mem_filter.mp ht).2
    have htc : t c = π c a := by simpa [row] using congrArg (π c) htr
    have hrep := hOldCover (replaceAt d t b) (by simpa [replaceAt] using hb)
    rw [hr, hωInv] at hrep
    simpa [replaceAt, hcd, htc, g, B, htMax] using hrep
  have proj (t) : r t ≤ g (row (t c)) (t d) := by
    rw [hr]
    dsimp [g,row]
    rw [(π c).apply_symm_apply]
    exact add_le_add_left (hdomω t) _
  have diag_eq (a) (ha : a ≠ e) : g a a = z (d,a) := by
    have ht : r (tcan a) = z (d,a) := (hqtight (tcan a) (hcan_old a ha)).trans (by rw [hcan_d])
    have hlo := proj (tcan a)
    rw [hrow, hcan_d, ht] at hlo
    exact le_antisymm (gupper a a ha) hlo
  have hLoss (a) (ha : a ≠ e) : loss a = 0 := by
    have h1 := diag_eq a ha
    have h2 := hqtight (tcan a) (hcan_old a ha)
    rw [hr, hcan_d] at h2
    dsimp [loss,g,tcan] at *
    linarith
  have hLossTotal : (∑ a, loss a) ≤ h := by
    have hsum := Finset.sum_eq_single e (fun a _ ha => hLoss a ha)
      (fun he => (he (Finset.mem_univ _)).elim : e ∉ Finset.univ → loss e = 0)
    rw [hsum]
    dsimp [loss,h]
    linarith
  have hnon : 0 ≤ h := hω0.trans (Finset.le_sup' ω (hch e))
  have hfree (a) (_ha : a ≠ e) : h ≤ g e a := by dsimp [h,g]; linarith [hA (π c e) a]
  have hdiag (a) (ha : a ≠ e) : h ≤ g a a :=
    (hfree a ha).trans ((gupper e a ha).trans_eq ((diag_eq a ha).symm))
  have hdom (a b) (hb : b ≠ e) : g a b ≤ g b b :=
    (gupper a b hb).trans_eq (diag_eq b hb).symm
  have hscore (a b : J) : r (fun v => if v = d then b else tcan a v) =
      g a b - loss a := by
    change r (replaceAt d (tcan a) b) = _
    rw [hr, hωInv]
    simp only [replaceAt, hcd, if_false, if_true]
    dsimp [g,loss,tcan]
    ring
  have holdVal : (∑ t ∈ Q, r t) = M.v S - (∑ x, off x) := by
    simp only [r, Finset.sum_sub_distrib, hv, hoffEq]
    rfl
  have hMaxPerfect (P : Finset (V → J)) (hpm : GIsMatching P) (hpc : P.card = Fintype.card J) :
      (∑ t ∈ P, r t) ≤ M.v univ - (∑ x, off x) := by
    simp only [r, Finset.sum_sub_distrib, perfect_matching_pay P hpm hpc off]
    exact sub_le_sub_right ((gm_worth_le_v M).2 P univ hpm (fun _ _ => Finset.subset_univ _)) _
  have oldBound (P : Finset (V → J)) (hp : P ∈ gmatchingsIn S) :
      (∑ t ∈ P, r t) ≤ M.v S - (∑ x, off x) := by
    let zend : V × J → ℝ := fun x => if x.1 = d ∧ x ∈ S then z x else 0
    have hpay (t) (ht : t ∈ P) : gpay zend t = z (d,t d) := by
      have hmem : (d,t d) ∈ S := coveredTeam_member P S hp ht ((mem_gmembers t _).mpr rfl)
      unfold gpay zend
      rw [Finset.sum_eq_single d]
      · simp [hmem]
      · intro v _ hne
        simp [hne]
      · simp
    have hzend (x) : 0 ≤ zend x := by
      dsimp [zend]
      split
      · exact hz.1 _ (by tauto)
      · exact le_rfl
    have hoffS : (∑ x ∈ S, off x) = ∑ x, off x :=
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
        have eq : x = (d,e) := by simpa [S, oldCoalition] using hx
        simp [eq, off, keepOutside])
    have hfin : (∑ x ∈ S, zend x) = M.v S - ∑ x, off x := by
      have hsum : (∑ x ∈ S, (off x + zend x)) = ∑ x ∈ S, z x := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x.1 = d <;> simp [off, keepOutside, zend, hx, h]
      rw [Finset.sum_add_distrib, hoffS, hz.2.2] at hsum
      linarith
    have hpt (t) (ht : t ∈ P) : r t ≤ gpay zend t := by
      rw [hpay t ht]
      exact hOldCover _ ((oldCoalition_team d e t).mp (coveredTeam_member P S hp ht))
    exact (Finset.sum_le_sum hpt).trans ((matching_pay_le S P hp zend hzend).trans_eq hfin)
  have mono : M.v S ≤ M.v univ := worth_monotone M (Finset.subset_univ _)
  constructor
  · intro P hP
    have hm : GIsMatching P := (Finset.mem_filter.mp hP).2.1
    have hsum : (∑ t ∈ P, s t) =
        (∑ t ∈ P, r t) - if (d,e) ∈ P.biUnion gmembers then Δ else 0 := by
      simp only [s, Finset.sum_sub_distrib, matching_lump _ _ P hm]
    rw [hsum]
    split
    · rename_i hent
      obtain ⟨t,ht,htent⟩ := Finset.mem_biUnion.mp hent
      have hd : t d = e := (mem_gmembers t _).mp htent
      have hcard : P.card ≤ Fintype.card J := by
        obtain ⟨_, _, hc, _⟩ := matching_project_assignment g P hm c d
        rw [← hc]
        exact Finset.card_le_univ _
      rcases lt_or_eq_of_le hcard with hp|hp
      · obtain ⟨R,hRm,hRc,_,hw⟩ := lift_completion_to_matching g r P hm c d hcd row e t ht hd hp h
          hdom hdiag hfree hnon tcan hrow (fun v _ => (π v).injective) loss hLossTotal
          (fun a _ => proj a) hscore
        exact sub_le_sub_right (hw.trans (hMaxPerfect R hRm hRc)) _
      · exact sub_le_sub_right (hMaxPerfect P hm hp) _
    · rename_i hn
      have hPS : P ∈ gmatchingsIn S := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1,hm,fun t ht => ?_⟩
        exact (oldCoalition_team d e t).mpr (fun eq =>
          hn (Finset.mem_biUnion.mpr ⟨t,ht,(mem_gmembers t _).mpr eq⟩))
      rw [sub_zero]
      dsimp [Δ]
      linarith [oldBound P hPS]
  · refine ⟨Q,hQ,?_⟩
    have hne : (d,e) ∉ Q.biUnion gmembers := by
      intro he
      obtain ⟨t,ht,hmem⟩ := Finset.mem_biUnion.mp he
      exact hqOld t ht ((mem_gmembers t _).mp hmem)
    simp only [s, Finset.sum_sub_distrib, matching_lump _ _ Q hqm, if_neg hne, sub_zero, holdVal]
    dsimp [Δ]
    ring

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.endpoint_residual
