import O1EssentialCompression

namespace O1Unfolding.CanonicalPresentation

open Function DecisionTree RankedBDD

abbrev Key (n : ℕ) := (Fin n → Bool) → Bool

def EssentialFn (f : Key n) (i : Fin n) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def child (f : Key n) (i : Fin n) (b : Bool) : Key n := fun x => f (update x i b)

noncomputable def active (f : Key n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (EssentialFn f)

theorem active_mem (f : Key n) (i : Fin n) : i ∈ active f ↔ EssentialFn f i := by
  classical
  simp [active]

theorem child_inessential (f : Key n) (i : Fin n) (b : Bool) :
    ¬ EssentialFn (child f i b) i := by
  rintro ⟨x,y,hxy,hne⟩
  apply hne
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj,hxy j hj]

theorem child_essential_imp {f : Key n} {i j : Fin n} {b : Bool}
    (h : EssentialFn (child f i b) j) : EssentialFn f j := by
  obtain ⟨x,y,hxy,hne⟩ := h
  refine ⟨update x i b,update y i b,?_,hne⟩
  intro k hk
  by_cases hki : k = i
  · subst k; simp
  · simp [hki,hxy k hk]

theorem active_child_lt {f : Key n} {i : Fin n} (hi : i ∈ active f) (b : Bool) :
    (active (child f i b)).card < (active f).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  refine ⟨fun j hj => (active_mem f j).2 (child_essential_imp ((active_mem _ _).1 hj)),?_⟩
  intro e
  exact child_inessential f i b ((active_mem _ _).1 (e.symm ▸ hi))

theorem inessential_update {f : Key n} {i : Fin n} (h : ¬ EssentialFn f i)
    (x : Fin n → Bool) (b : Bool) : f (update x i b) = f x := by
  by_contra hne
  apply h
  exact ⟨update x i b,x,fun j hj => by simp [hj],hne⟩

theorem active_empty_constant (f : Key n) (he : ¬ (active f).Nonempty) (x : Fin n → Bool) :
    f x = f (fun _ => false) := by
  by_cases h : (DecisionTree.support x).Nonempty
  · obtain ⟨i,hi⟩ := h
    have hi' : x i = true := by simpa [DecisionTree.support] using hi
    have hss : (DecisionTree.support (DecisionTree.flip x i)).card <
        (DecisionTree.support x).card := by
      rw [support_flip_true x i hi']
      exact Finset.card_erase_lt_of_mem hi
    have hi0 : ¬ EssentialFn f i := fun h => he ⟨i,(active_mem f i).2 h⟩
    exact (inessential_update hi0 x (!x i)).symm.trans
      (active_empty_constant f he (DecisionTree.flip x i))
  · have hm : x = fun _ => false := by
      funext j
      have hx : j ∉ DecisionTree.support x := fun hj => h ⟨j,hj⟩
      simpa [DecisionTree.support] using hx
    rw [hm]
termination_by (DecisionTree.support x).card

theorem at_update_self (f : Key n) (i : Fin n) (x : Fin n → Bool) :
    child f i (x i) x = f x := by
  simp [child,update_eq_self]

theorem essential_children_distinct {f : Key n} {i : Fin n} (hi : EssentialFn f i) :
    child f i false ≠ child f i true := by
  intro h
  obtain ⟨x,y,hxy,hne⟩ := hi
  apply hne
  have hup (b : Bool) : update x i b = update y i b := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj,hxy j hj]
  have hb (b : Bool) : child f i b x = child f i b y := congrArg f (hup b)
  have hx := at_update_self f i x
  have hy := at_update_self f i y
  cases hxi : x i <;> cases hyi : y i <;> rw [hxi] at hx <;> rw [hyi] at hy <;>
    rw [← hx,← hy] <;> (try rw [h]) <;> exact hb true

noncomputable def nodeLabel (f : Key n) : Label n (Key n) := by
  classical
  exact if h : (active f).Nonempty then
    .branch ((active f).min' h) (child f ((active f).min' h) false)
      (child f ((active f).min' h) true)
    else .terminal (f (fun _ => false))

theorem branch_spec {f : Key n} {i : Fin n} {l r : Key n}
    (h : nodeLabel f = .branch i l r) :
    ∃ hactive : (active f).Nonempty, (active f).min' hactive = i ∧
      child f i false = l ∧ child f i true = r := by
  classical
  unfold nodeLabel at h
  split at h
  · rename_i hn
    simp only [Label.branch.injEq] at h
    obtain ⟨rfl,hl,hr⟩ := h
    exact ⟨hn,rfl,hl,hr⟩
  · cases h

theorem terminal_spec {f : Key n} {b : Bool} (h : nodeLabel f = .terminal b) :
    f = fun _ => b := by
  classical
  unfold nodeLabel at h
  split at h
  · cases h
  · rename_i hn
    injection h with h
    funext x
    exact (active_empty_constant f hn x).trans h

theorem terminal_label (b : Bool) : nodeLabel (fun _ : Fin n → Bool => b) = .terminal b := by
  classical
  have h : ¬ (active (fun _ : Fin n → Bool => b)).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨x,y,_,hne⟩ := (active_mem _ _).1 hi
    exact hne rfl
  simp [nodeLabel,h]

noncomputable def diagram (n : ℕ) : RankedBDD n (Key n) where
  label := nodeLabel
  rank := fun f => (active f).card
  childRank := by
    intro v i l r h
    obtain ⟨hact,rfl,hl,hr⟩ := branch_spec h
    exact ⟨hl ▸ active_child_lt (Finset.min'_mem _ hact) false,
      hr ▸ active_child_lt (Finset.min'_mem _ hact) true⟩

theorem ordered (n : ℕ) : (diagram n).Ordered := by
  intro v i l r hl u hu j a b hj
  obtain ⟨hv,hi,hl',hr'⟩ := branch_spec hl
  obtain ⟨hu',hj',_,_⟩ := branch_spec hj
  have hmem : j ∈ active u := hj' ▸ Finset.min'_mem _ hu'
  have hui (c : Bool) (hc : u = child v i c) : i < j := by
    rw [hc] at hmem
    have hm : j ∈ active v :=
      (active_mem _ _).2 (child_essential_imp ((active_mem _ _).1 hmem))
    have hjn : i ≠ j := by
      intro e
      have hm' : i ∈ active (child v i c) := e.symm ▸ hmem
      exact child_inessential v i c ((active_mem _ _).1 hm')
    have hle := Finset.min'_le _ _ hm
    rw [hi] at hle
    exact lt_of_le_of_ne hle hjn
  rcases hu with he | he
  · exact hui false (he.trans hl'.symm)
  · exact hui true (he.trans hr'.symm)

theorem label_unique (n : ℕ) : Function.Injective (@nodeLabel n) := by
  intro f g h
  cases hl : nodeLabel f with
  | terminal b =>
    exact (terminal_spec hl).trans (terminal_spec (h.symm.trans hl)).symm
  | branch i l r =>
    obtain ⟨_,_,ha,hb⟩ := branch_spec hl
    obtain ⟨_,_,hc,hd⟩ := branch_spec (h.symm.trans hl)
    funext x
    have hf := at_update_self f i x
    have hg := at_update_self g i x
    cases hx : x i <;> rw [hx] at hf hg
    · rw [← hf,← hg,ha,hc]
    · rw [← hf,← hg,hb,hd]

theorem reduced (n : ℕ) (f : Key n) :
    (diagram n).FullyReduced f (fun _ => false) (fun _ => true) := by
  refine ⟨⟨terminal_label false,terminal_label true,?_,?_⟩,?_⟩
  · intro v _ b h
    have h' := terminal_spec h
    cases b <;> exact h'
  · intro v _ i l r h
    obtain ⟨hn,hi,hl,hr⟩ := branch_spec h
    have hmem := hi ▸ Finset.min'_mem _ hn
    have hne := essential_children_distinct ((active_mem v i).1 hmem)
    rw [hl,hr] at hne
    exact hne
  · exact fun _ _ _ _ e => label_unique n e

theorem eval_correct (f : Key n) (x : Fin n → Bool) : (diagram n).eval x f = f x := by
  cases h : (diagram n).label f with
  | terminal b =>
    have hf := congrFun (terminal_spec h) x
    rw [RankedBDD.eval,h,hf]
  | branch i l r =>
    have hlt := (diagram n).childRank f i l r h
    change (active l).card < (active f).card ∧ (active r).card < (active f).card at hlt
    rw [RankedBDD.eval,h]
    change (if x i then (diagram n).eval x r else (diagram n).eval x l) = f x
    obtain ⟨_,_,hl,hr⟩ := branch_spec h
    have hself := at_update_self f i x
    cases hx : x i
    · rw [hx] at hself
      have he := eval_correct l x
      simpa only [hx, Bool.false_eq_true, if_false] using he.trans (congrFun hl.symm x |>.trans hself)
    · rw [hx] at hself
      have he := eval_correct r x
      simpa only [hx, if_true] using he.trans (congrFun hr.symm x |>.trans hself)
termination_by (active f).card
decreasing_by all_goals first | exact hlt.1 | exact hlt.2

noncomputable def presentation (f : Key n) : OrderedPresentation f := by
  classical
  exact {
    K := Key n
    fin := inferInstance
    g := diagram n
    root := f
    zero := fun _ => false
    one := fun _ => true
    order := Equiv.refl _
    ordered := (diagram n).orderedBy_id (ordered n)
    reduced := reduced n f
    correct := eval_correct f
  }

theorem exists_optimal (f : Key n) : ∃ B, OrderedPresentation.IsMinimum (f := f) B :=
  OrderedPresentation.exists_minimum ⟨presentation f⟩

#print axioms presentation
#print axioms exists_optimal


theorem positive_size_of_not_constant {f : Key n} {B : ℕ}
    (hB : OrderedPresentation.IsMinimum (f := f) B) (hf : ¬∃ b, f = fun _ => b) :
    0 < B := by
  obtain ⟨P,hP⟩ := hB.1
  letI := P.fin
  cases h : P.g.label P.root with
  | terminal b =>
    apply False.elim
    apply hf
    refine ⟨b,?_⟩
    funext x
    rw [← P.correct x,RankedBDD.eval,h]
  | branch i l r =>
    have hm : P.root ∈ P.g.branchFinset P.root := by
      classical
      simp only [RankedBDD.branchFinset,Finset.mem_filter,Finset.mem_univ,true_and,ReachableBranch]
      exact ⟨.root,i,l,r,h⟩
    have he := Finset.card_pos.mpr ⟨P.root,hm⟩
    change 0 < P.size at he
    rwa [hP] at he

theorem lemma_O1 {n : ℕ} (hn : 3 ≤ n) (f : Key n) :
    ∃ D B, DecisionTree.IsMinSize f D ∧ OrderedPresentation.IsMinimum (f := f) B ∧
      (D:ℚ)/(B:ℚ) ≤ RankedBDD.ratioThreshold n ∧
      ((D:ℚ)/(B:ℚ) = RankedBDD.ratioThreshold n ↔
        f = DecisionTree.oddParity ∨ f = (fun x => !DecisionTree.oddParity x)) := by
  obtain ⟨D,hD⟩ := DecisionTree.exists_isMinSize (f := f) (by
    obtain ⟨t,ht,_⟩ := DecisionTree.exists_represents_le_pow f
    exact ⟨t,ht⟩)
  obtain ⟨B,hB⟩ := exists_optimal f
  exact ⟨D,B,hD,hB,OrderedPresentation.ratio_bound_of_minimum hn hD hB,
    OrderedPresentation.minimum_ratio_equality_iff hn hD hB⟩

#print axioms positive_size_of_not_constant
#print axioms lemma_O1

end O1Unfolding.CanonicalPresentation

