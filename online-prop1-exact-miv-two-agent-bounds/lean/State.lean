import Potential

namespace OnlinePropOne
open Real
open scoped Classical

structure State where
  seen : Agent → Bool
  tot : Pair
  own : Pair
  missed : Pair
  ordinaryTot : Pair
  ordinaryOwn : Pair

def initial : State := ⟨fun _ => false,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

noncomputable def firstMaximum (p : Pair) (S : State) (v : Pair) (i : Agent) : Bool :=
  !S.seen i && decide (v i = p i)

noncomputable def ordinary (p : Pair) (S : State) (v : Pair) (i : Agent) : ℝ :=
  if firstMaximum p S v i then 0 else v i

noncomputable def normalized (p : Pair) (S : State) (v : Pair) : Pair :=
  fun i => ordinary p S v i / p i

noncomputable def slack (p : Pair) (S : State) : Pair :=
  fun i => if p i=0 then beta else (p i + S.ordinaryOwn i - rho*(p i+S.ordinaryTot i)) / p i

def gained (w : Pair) (a i : Agent) : ℝ := if i=a then w i else 0

noncomputable def step (p : Pair) (S : State) (v : Pair) (a : Agent) : State :=
  { seen := fun i => S.seen i || firstMaximum p S v i
    tot := fun i => S.tot i+v i
    own := fun i => S.own i+gained v a i
    missed := fun i => if i=a then S.missed i else max (S.missed i) (v i)
    ordinaryTot := fun i => S.ordinaryTot i+ordinary p S v i
    ordinaryOwn := fun i => S.ordinaryOwn i+gained (ordinary p S v) a i }

noncomputable def onlineRecipient (p : Pair) (S : State) (v : Pair) : Agent :=
  chooseRecipient (slack p S) (normalized p S v)

noncomputable def advance (p : Pair) (S : State) (v : Pair) : State :=
  step p S v (onlineRecipient p S v)

def ItemOK (p v : Pair) : Prop := ∀ i, 0≤v i ∧ v i≤p i

structure Sound (p : Pair) (S : State) : Prop where
  potential_le : potential (slack p S) ≤ 1
  total : ∀ i, S.tot i = S.ordinaryTot i + if S.seen i then p i else 0
  own_ge : ∀ i, S.ordinaryOwn i ≤ S.own i
  reserve_pay : ∀ i, S.ordinaryOwn i + (if S.seen i then p i else 0) ≤ S.own i+S.missed i

theorem firstMaximum_true (p : Pair) (S : State) (v : Pair) (i : Agent)
    (h : firstMaximum p S v i = true) : S.seen i=false ∧ v i=p i := by
  simpa [firstMaximum] using h

theorem normalized_bounds (p : Pair) (S : State) (v : Pair) (hP : ∀ i, 0≤p i)
    (hv : ItemOK p v) (i : Agent) : 0≤normalized p S v i ∧ normalized p S v i≤1 := by
  have hOrd : 0≤ordinary p S v i ∧ ordinary p S v i≤p i := by
    unfold ordinary
    split
    · exact ⟨le_rfl,hP i⟩
    · exact hv i
  by_cases hz : p i=0
  · simp [normalized,hz]
  · exact ⟨div_nonneg hOrd.1 (hP i),(div_le_one (lt_of_le_of_ne (hP i) (Ne.symm hz))).mpr hOrd.2⟩

theorem step_slack (p : Pair) (S : State) (v : Pair) (a : Agent) :
    slack p (step p S v a) = nextSlack (slack p S) (normalized p S v) a := by
  funext i
  by_cases hz : p i=0
  · by_cases ha : i=a
    · subst a
      simp [slack,nextSlack,normalized,hz]
    · simp [slack,nextSlack,ha,normalized,hz]
  · by_cases ha : i=a
    · subst a
      simp only [slack,hz,if_false,step,gained,if_true,nextSlack,normalized]
      unfold beta
      ring
    · simp only [slack,hz,if_false,step,gained,ha,nextSlack,normalized]
      ring

theorem initial_sound (p : Pair) : Sound p initial := by
  have hi : slack p initial = fun _ => beta := by
    funext i
    by_cases h : p i=0
    · simp [slack,h]
    · simp only [slack,initial,h,if_false,add_zero]
      unfold beta
      field_simp
  refine ⟨?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hi,initial_potential]
  · simp [initial]
  · simp [initial]
  · simp [initial]

theorem step_accounting (p : Pair) (S : State) (v : Pair) (a : Agent) (hS : Sound p S) (hV : ∀ i, 0≤v i) (i : Agent) :
    let S' := step p S v a
    S'.tot i = S'.ordinaryTot i + (if S'.seen i then p i else 0) ∧
      S'.ordinaryOwn i ≤ S'.own i ∧
      S'.ordinaryOwn i + (if S'.seen i then p i else 0) ≤ S'.own i+S'.missed i := by
  have ht := hS.total i
  have ho := hS.own_ge i
  have hr := hS.reserve_pay i
  by_cases h : firstMaximum p S v i = true
  · obtain ⟨hSeen,hVal⟩ := firstMaximum_true p S v i h
    by_cases ha : i=a
    · subst a
      have hNon := hV i
      simp [step,ordinary,h,hSeen,hVal,gained] at ht hr hNon ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
    · simp [step,ordinary,h,hSeen,hVal,ha,gained] at ht hr ⊢
      exact ⟨by linarith,ho,add_le_add ho (le_max_right _ _)⟩
  · have hFalse : firstMaximum p S v i=false := Bool.eq_false_iff.mpr h
    by_cases ha : i=a
    · subst a
      simp [step,ordinary,hFalse,gained] at ht hr ⊢
      exact ⟨by linarith,ho,by linarith⟩
    · simp [step,ordinary,hFalse,ha,gained] at ht hr ⊢
      exact ⟨by linarith,ho,hr.trans (add_le_add le_rfl (le_max_left _ _))⟩

theorem advance_sound (p : Pair) (S : State) (v : Pair) (hP : ∀ i, 0≤p i)
    (hv : ItemOK p v) (hS : Sound p S) : Sound p (advance p S v) := by
  have ha (i : Agent) := step_accounting p S v (onlineRecipient p S v) hS (fun i => (hv i).1) i
  refine ⟨?_,fun i => (ha i).1,fun i => (ha i).2.1,fun i => (ha i).2.2⟩
  rw [advance,step_slack]
  exact (choose_potential_le _ _ (fun i => (normalized_bounds p S v hP hv i).1)
    (fun i => (normalized_bounds p S v hP hv i).2)).trans hS.potential_le

theorem advance_seen (p : Pair) (S : State) (v : Pair) (i : Agent) :
    (advance p S v).seen i=true ↔ S.seen i=true ∨ v i=p i := by
  cases h : S.seen i <;> simp [advance,step,firstMaximum,h]

end OnlinePropOne
#print axioms OnlinePropOne.step_accounting
#print axioms OnlinePropOne.advance_sound
