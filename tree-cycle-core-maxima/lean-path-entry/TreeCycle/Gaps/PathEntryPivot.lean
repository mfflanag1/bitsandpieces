import TreeCycle.Gaps.PathEntryGlue

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V X Y J : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
variable [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

private theorem exists_zero_prefix_players (M : GMarket V J) (hM : ∀ t, 0 ≤ M.worth t)
    (d : V) (e : J) (z : V × J → ℝ) (hz : TeamCore M (oldCoalition d e) z) :
    ∃ u : V → J, u d = e ∧ ∀ v, v ≠ d → z (v,u v) = 0 := by
  classical
  obtain ⟨P,hP,_,hv⟩ := old_optimal_saturates M hM d e
  have hm : GIsMatching P := (Finset.mem_filter.mp hP).2.1
  obtain ⟨_,ho⟩ := optimal_matching_tight M _ z hz P hP hv
  obtain ⟨π,hπ,hchart⟩ := matching_index_permutations P hm d
  refine ⟨fun v => π v e, hπ e, fun v hv => ?_⟩
  have hx : (v,π v e) ∈ oldCoalition d e := Finset.mem_erase.mpr
    ⟨fun eq => hv (congrArg Prod.fst eq),Finset.mem_univ _⟩
  apply ho _ hx
  intro h
  obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp h
  have hi := ((Finset.mem_filter.mp hP).2.2) t ht
  have hn := (oldCoalition_team d e t).mp hi
  have hval := (mem_gmembers t _).mp he
  exact hn ((π v).injective ((hchart t ht v).trans hval))

variable {U : Type*} [Fintype U] [DecidableEq U]

private noncomputable def sideChoices (d : U) (j : J) : Finset (U → J) :=
  Finset.univ.filter (fun t => t d = j)

private theorem sideChoices_nonempty (d : U) (j : J) : (sideChoices d j).Nonempty := by
  exact ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

private noncomputable def sideResidualMax (d : U) (φ : (U → J) → ℝ) (j : J) :=
  (sideChoices d j).sup' (sideChoices_nonempty d j) φ

private theorem residual_bounded (d : U) (φ : (U → J) → ℝ) (t : U → J) :
    φ t ≤ sideResidualMax d φ (t d) := by
  classical
  have h : t ∈ sideChoices d (t d) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact Finset.le_sup' φ h

private theorem residual_attained (d : U) (φ : (U → J) → ℝ) (j : J) :
    ∃ t, t d = j ∧ φ t = sideResidualMax d φ j := by
  classical
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup' (sideChoices_nonempty d j) φ
  exact ⟨t,(Finset.mem_filter.mp ht).2,he.symm⟩

private theorem team_cover_pays_value (M : GMarket U J) (S : Finset (U × J))
    (p : U × J → ℝ) (h0 : ∀ x ∈ S, 0 ≤ p x)
    (h : ∀ t, gmembers t ⊆ S → M.worth t ≤ gpay p t) :
    M.v S ≤ ∑ x ∈ S, p x := by
  classical
  unfold GMarket.v
  apply Finset.sup'_le
  intro P hP
  obtain ⟨_,hm,hsub⟩ := Finset.mem_filter.mp hP
  calc
    _ ≤ ∑ t ∈ P, gpay p t := Finset.sum_le_sum (fun t ht => h t (hsub t ht))
    _ = ∑ x ∈ P.biUnion gmembers, p x := ((gm_sum_biUnion p).2 P hm).symm
    _ ≤ ∑ x ∈ S, p x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub) (fun x hx _ => h0 x hx)

variable (C : PivotChart V X Y)

/-- Split any prescribed original old-core payoff into two old-core payoffs.
The split is exact off the shared sector, and both side maxima are covered by
the originally allotted shared payoff. -/
theorem pivot_split_old_core (M : GMarket V J) (ML : GMarket X J) (MR : GMarket Y J)
    (hL : ∀ t, 0 ≤ ML.worth t) (hR : ∀ t, 0 ≤ MR.worth t)
    (hW : ∀ t, M.worth t = ML.worth (t ∘ C.l) + MR.worth (t ∘ C.r))
    (e : J) (z : V × J → ℝ) (hz : TeamCore M (oldCoalition C.d e) z) :
    ∃ a b, TeamCore ML (oldCoalition C.dl e) a ∧ TeamCore MR (oldCoalition C.dr e) b ∧
      (∀ x, x.1 ≠ C.dl → a x = z (C.l x.1,x.2)) ∧
      ∀ x, x.1 ≠ C.dr → b x = z (C.r x.1,x.2) := by
  classical
  have hM t : 0 ≤ M.worth t := hW t ▸ add_nonneg (hL _) (hR _)
  obtain ⟨u,hu,hz0⟩ := exists_zero_prefix_players M hM C.d e z hz
  let zL : X × J → ℝ := fun x => z (C.l x.1,x.2)
  let zR : Y × J → ℝ := fun x => z (C.r x.1,x.2)
  let offL := keepOutside C.dl zL
  let offR := keepOutside C.dr zR
  let f := fun t => ML.worth t - gpay offL t
  let g := fun t => MR.worth t - gpay offR t
  let A := sideResidualMax C.dl f
  let B := sideResidualMax C.dr g
  let a : X × J → ℝ := fun x => if x.1 = C.dl then A x.2 else zL x
  let b : Y × J → ℝ := fun x => if x.1 = C.dr then B x.2 else zR x
  have hAff : keepOutside C.dl a = offL := by
    funext x
    by_cases h : x.1 = C.dl <;> simp [a, offL, keepOutside, h]
  have hBff : keepOutside C.dr b = offR := by
    funext x
    by_cases h : x.1 = C.dr <;> simp [b, offR, keepOutside, h]
  have ha (t : X → J) : gpay a t = gpay offL t + A (t C.dl) := by
    rw [outside_pay_decomp C.dl a, hAff]
    simp [a]
  have hb (t : Y → J) : gpay b t = gpay offR t + B (t C.dr) := by
    rw [outside_pay_decomp C.dr b, hBff]
    simp [b]
  have hA0 (j : J) : 0 ≤ A j := by
    let t := replaceAt C.dl (u ∘ C.l) j
    have ht : t C.dl = j := if_pos rfl
    have htmax : f t ≤ A j := ht ▸ residual_bounded C.dl f t
    dsimp [f] at htmax
    rw [show gpay offL t = 0 by
      change gpay (keepOutside C.dl zL) (replaceAt C.dl (u ∘ C.l) j) = 0
      rw [outside_replace]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = C.dl
      · simp [keepOutside, hi]
      · have hne : C.l i ≠ C.d := fun eq => hi (C.l.injective (eq.trans C.ld.symm))
        simpa [keepOutside, hi,zL] using hz0 (C.l i) hne] at htmax
    linarith [hL t]
  have hB0 (j : J) : 0 ≤ B j := by
    let t := replaceAt C.dr (u ∘ C.r) j
    have ht : t C.dr = j := if_pos rfl
    have htmax : g t ≤ B j := ht ▸ residual_bounded C.dr g t
    dsimp [g] at htmax
    rw [show gpay offR t = 0 by
      change gpay (keepOutside C.dr zR) (replaceAt C.dr (u ∘ C.r) j) = 0
      rw [outside_replace]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = C.dr
      · simp [keepOutside, hi]
      · have hne : C.r i ≠ C.d := fun eq => hi (C.r.injective (eq.trans C.rd.symm))
        simpa [keepOutside, hi,zR] using hz0 (C.r i) hne] at htmax
    linarith [hR t]
  have hNNL (x : X × J) (_hx : x ∈ oldCoalition C.dl e) : 0 ≤ a x := by
    dsimp [a]
    by_cases hx : x.1 = C.dl
    · simpa [hx] using hA0 x.2
    · have hne : C.l x.1 ≠ C.d := fun eq => hx (C.l.injective (eq.trans C.ld.symm))
      have hm : (C.l x.1,x.2) ∈ oldCoalition C.d e :=
        Finset.mem_erase.mpr ⟨fun eq => hne (congrArg Prod.fst eq),Finset.mem_univ _⟩
      simpa [hx,zL] using hz.1 _ hm
  have hNNR (x : Y × J) (_hx : x ∈ oldCoalition C.dr e) : 0 ≤ b x := by
    dsimp [b]
    by_cases hx : x.1 = C.dr
    · simpa [hx] using hB0 x.2
    · have hne : C.r x.1 ≠ C.d := fun eq => hx (C.r.injective (eq.trans C.rd.symm))
      have hm : (C.r x.1,x.2) ∈ oldCoalition C.d e :=
        Finset.mem_erase.mpr ⟨fun eq => hne (congrArg Prod.fst eq),Finset.mem_univ _⟩
      simpa [hx,zR] using hz.1 _ hm
  have hCl (t : X → J) : ML.worth t ≤ gpay a t := by
    rw [ha]
    have h : f t ≤ A (t C.dl) := residual_bounded C.dl f t
    dsimp [f] at h
    linarith
  have hCr (t : Y → J) : MR.worth t ≤ gpay b t := by
    rw [hb]
    have h : g t ≤ B (t C.dr) := residual_bounded C.dr g t
    dsimp [g] at h
    linarith
  have hOff (t : V → J) :
      gpay (keepOutside C.d z) t = gpay offL (t ∘ C.l) + gpay offR (t ∘ C.r) := by
    have he : joinPay C offL offR = keepOutside C.d z := by
      funext x
      rcases x with ⟨v,j⟩
      by_cases hv : v = C.d
      · subst v
        simp [joinPay_center, offL, offR, keepOutside]
      · rcases C.cover v with ⟨i,rfl⟩|⟨i,rfl⟩
        · have hi : i ≠ C.dl := fun eq => hv (eq ▸ C.ld)
          simpa [keepOutside,offL,zL,hi,hv] using joinPay_left C offL offR hi j
        · have hi : i ≠ C.dr := fun eq => hv (eq ▸ C.rd)
          simpa [keepOutside,offR,zR,hi,hv] using joinPay_right C offL offR hi j
    rw [← he, gpay_joinPay]
  have hcentral (j : J) (hj : j ≠ e) : A j + B j ≤ z (C.d,j) := by
    obtain ⟨s,hs,hsa⟩ := residual_attained C.dl f j
    obtain ⟨t,ht,htb⟩ := residual_attained C.dr g j
    let v := join C s t
    have hvl : v ∘ C.l = s := funext (join_left C s t)
    have hvr : v ∘ C.r = t := funext (join_right C s t (hs.trans ht.symm))
    have hvd : v C.d = j := by
      rw [← C.ld]
      exact (join_left C s t C.dl).trans hs
    have hV := hz.2.1 v ((oldCoalition_team C.d e v).mpr (hvd.symm ▸ hj))
    rw [hW, hvl,hvr,outside_pay_decomp, hOff, hvl,hvr,hvd] at hV
    dsimp [f,g] at hsa htb
    linarith
  have htot : (∑ x ∈ oldCoalition C.dl e, a x) +
      (∑ x ∈ oldCoalition C.dr e, b x) ≤ M.v (oldCoalition C.d e) := by
    rw [← joinPay_old_total C a b e, ← hz.2.2]
    apply Finset.sum_le_sum
    rintro ⟨v,j⟩ hx
    by_cases hv : v = C.d
    · subst v
      have hj : j ≠ e := fun eq => (Finset.mem_erase.mp hx).1 (Prod.ext rfl eq)
      simpa [joinPay_center,a,b] using hcentral j hj
    · rcases C.cover v with ⟨i,rfl⟩|⟨i,rfl⟩
      · have hne : i ≠ C.dl := fun eq => hv (eq ▸ C.ld)
        rw [joinPay_left C a b hne]
        simp [a,hne,zL]
      · have hne : i ≠ C.dr := fun eq => hv (eq ▸ C.rd)
        rw [joinPay_right C a b hne]
        simp [b,hne,zR]
  have hl := team_cover_pays_value ML (oldCoalition C.dl e) a hNNL (fun t _ => hCl t)
  have hr := team_cover_pays_value MR (oldCoalition C.dr e) b hNNR (fun t _ => hCr t)
  have hsplit := pivot_values C M ML MR hL hR hW (Finset.univ.erase e)
  simp only [atLabels_old] at hsplit
  refine ⟨a,b,⟨hNNL,fun t _ => hCl t,by linarith⟩,
    ⟨hNNR,fun t _ => hCr t,by linarith⟩,fun x hx => ?_,fun x hx => ?_⟩
  · simp [a,zL,hx]
  · simp [b,zR,hx]

/-- Exact original protected-entry conclusion at one sector. -/
def ProtectedEntryAt (M : GMarket U J) (d : U) : Prop :=
  ∀ (e : J) (z : U × J → ℝ), TeamCore M (oldCoalition d e) z →
    ∃ y ∈ M.core, y (d,e) = M.v univ - M.v (oldCoalition d e) ∧
      ∀ x, x.1 ≠ d → z x ≤ y x

/-- Join the two endpoint conclusions, preserving every nonpivot payoff
of the same prescribed allocation on the original old market. -/
theorem pivot_entry (M : GMarket V J) (ML : GMarket X J) (MR : GMarket Y J)
    (hL : ∀ t, 0 ≤ ML.worth t) (hR : ∀ t, 0 ≤ MR.worth t)
    (hW : ∀ t, M.worth t = ML.worth (t ∘ C.l) + MR.worth (t ∘ C.r))
    (hl : ProtectedEntryAt ML C.dl) (hr : ProtectedEntryAt MR C.dr) :
    ProtectedEntryAt M C.d := by
  classical
  intro e z hz
  obtain ⟨a,b,ha,hb,hal,hbr⟩ := pivot_split_old_core C M ML MR hL hR hW e z hz
  obtain ⟨p,hp,hpe,hpb⟩ := hl e a ha
  obtain ⟨q,hq,hqe,hqb⟩ := hr e b hb
  obtain ⟨hp0,hpc,hpt⟩ := (gm_mem_core_iff ML p).mp hp
  obtain ⟨hq0,hqc,hqt⟩ := (gm_mem_core_iff MR q).mp hq
  have hfull := pivot_values C M ML MR hL hR hW (Finset.univ : Finset J)
  rw [atLabels_full, atLabels_full, atLabels_full] at hfull
  have hold := pivot_values C M ML MR hL hR hW (Finset.univ.erase e)
  simp only [atLabels_old] at hold
  refine ⟨joinPay C p q, (gm_mem_core_iff M _).mpr ⟨?_,?_ ,?_⟩,?_ ,?_⟩
  · rintro ⟨v,j⟩
    by_cases hv : v = C.d
    · subst v
      rw [joinPay_center]
      exact add_nonneg (hp0 _) (hq0 _)
    · rcases C.cover v with ⟨i,rfl⟩|⟨i,rfl⟩
      · have hi : i ≠ C.dl := fun eq => hv (eq ▸ C.ld)
        rw [joinPay_left C p q hi]
        exact hp0 _
      · have hi : i ≠ C.dr := fun eq => hv (eq ▸ C.rd)
        rw [joinPay_right C p q hi]
        exact hq0 _
  · intro t
    rw [hW, gpay_joinPay]
    exact add_le_add (hpc _) (hqc _)
  · rw [joinPay_total, hpt, hqt, hfull]
  · rw [joinPay_center, hpe, hqe, hfull, hold]
    ring
  · rintro ⟨v,j⟩ hv
    rcases C.cover v with ⟨i,rfl⟩|⟨i,rfl⟩
    · have hi : i ≠ C.dl := fun eq => hv (eq ▸ C.ld)
      rw [joinPay_left C p q hi, ← hal (i,j) hi]
      exact hpb (i,j) hi
    · have hi : i ≠ C.dr := fun eq => hv (eq ▸ C.rd)
      rw [joinPay_right C p q hi, ← hbr (i,j) hi]
      exact hqb (i,j) hi

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.pivot_entry
