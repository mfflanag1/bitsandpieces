import O1Unfolding

namespace O1Unfolding.DecisionTree

open Function

def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

def Matches (S : Finset (Fin n)) (x y : Fin n → Bool) : Prop :=
  ∀ j ∈ S, y j = x j

def FlipsOn (t : DecisionTree n) (S : Finset (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ y, Matches S x y → ∀ i, i ∉ S → t.eval y ≠ t.eval (flip y i)

theorem leaves_ge_pow_of_flipsOn (t : DecisionTree n) (used : List (Fin n))
    (hr : t.ReadOnce used) (x : Fin n → Bool) (hf : FlipsOn t used.toFinset x) :
    2^(n-used.toFinset.card) ≤ t.leaves := by
  induction t generalizing used x with
  | leaf b =>
    have hfull : used.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hn
      exact (hf x (fun _ _ => rfl) i hn) rfl
    simp [hfull,leaves]
  | branch i l r ihl ihr =>
    obtain ⟨hi,hl,hr⟩ := hr
    have hi' : i ∉ used.toFinset := by simpa using hi
    have hf' (b : Bool) : FlipsOn (if b then r else l) (i::used).toFinset
        (Function.update x i b) := by
      intro y hy j hj
      have hji : j ≠ i := by
        intro e
        subst j
        apply hj
        simp
      have hj' : j ∉ used.toFinset := by simpa [hji] using hj
      have hy' : Matches used.toFinset x y := by
        intro k hk
        have hki : k ≠ i := fun h => hi' (h ▸ hk)
        simpa [Function.update_of_ne hki] using hy k (by simp [hk])
      have hval : y i = b := by simpa using hy i (by simp)
      have hflip : flip y j i = b := by
        rwa [flip, Function.update_of_ne hji.symm]
      have hne := hf y hy' j hj'
      cases b <;> simpa [eval,hval,hflip] using hne
    have ll := ihl (i::used) hl (Function.update x i false) (by simpa using hf' false)
    have rr := ihr (i::used) hr (Function.update x i true) (by simpa using hf' true)
    have hc : (i::used).toFinset.card = used.toFinset.card + 1 := by
      simp [hi']
    have hn : used.toFinset.card+1 ≤ n := by
      rw [← hc]
      simpa using (Finset.card_le_univ (i :: used).toFinset)
    rw [hc] at ll rr
    have he : n-used.toFinset.card = (n-(used.toFinset.card+1))+1 := by omega
    rw [he,pow_succ,leaves]
    omega

theorem full_of_all_flips {f : (Fin n → Bool) → Bool} {t : DecisionTree n}
    (ht : t.Represents f) (hf : ∀ x i, f x ≠ f (flip x i)) :
    2^n ≤ t.leaves := by
  have h : FlipsOn t ([] : List (Fin n)).toFinset (fun _ => false) := by
    intro x _ i _
    simpa only [ht.2] using hf x i
  simpa using t.leaves_ge_pow_of_flipsOn [] ht.1 (fun _ => false) h

def tab (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : List (Fin n) → DecisionTree n
  | [] => .leaf (f x)
  | j::js => .branch j (tab f (update x j false) js) (tab f (update x j true) js)

def merge (j : Fin n) : DecisionTree n → DecisionTree n → DecisionTree n
    | .leaf a, .leaf b => if a = b then .leaf a else .branch j (.leaf a) (.leaf b)
    | l, r => .branch j l r

def collapse : DecisionTree n → DecisionTree n
  | .leaf b => .leaf b
  | .branch j l r => merge j (collapse l) (collapse r)

theorem merge_leaves_le (j : Fin n) (a b : DecisionTree n) :
    (merge j a b).leaves ≤ a.leaves + b.leaves := by
  cases a <;> cases b <;> simp only [merge, leaves]
  try (split <;> simp [leaves])
  all_goals omega

theorem tab_eval_of_agree (f : (Fin n → Bool) → Bool) (x y : Fin n → Bool)
    (js : List (Fin n)) (h : ∀ j ∉ js, x j = y j) :
    (tab f x js).eval y = f y := by
  induction js generalizing x with
  | nil =>
    have hh : x = y := funext (fun j => h j (by simp))
    simp [hh,tab,eval]
  | cons j js ih =>
    have hu : ∀ k ∉ js, update x j (y j) k = y k := by
      intro k hk
      by_cases hj : k = j
      · subst k
        simp
      · exact (update_of_ne hj _ _).trans (h k (by simpa [hj] using hk))
    cases hy : y j
    · simpa [tab,eval,hy] using ih (update x j (y j)) hu
    · simpa [tab,eval,hy] using ih (update x j (y j)) hu

theorem tab_readOnce (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (js used : List (Fin n)) (hn : js.Nodup) (hd : ∀ j ∈ js, j ∉ used) :
    (tab f x js).ReadOnce used := by
  induction js generalizing used x with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hn
    have hd' : ∀ k ∈ js, k ∉ j::used := by
      intro k hk
      have hki : k ≠ j := fun h => hj (h ▸ hk)
      simp [hki,hd k (List.mem_cons_of_mem _ hk)]
    exact ⟨hd j (by simp),ih _ _ hs hd', ih _ _ hs hd'⟩

theorem tab_leaves (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (js : List (Fin n)) :
    (tab f x js).leaves = 2^js.length := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [tab,leaves,List.length_cons,ih,pow_succ]
    omega

theorem collapse_eval (t : DecisionTree n) (x : Fin n → Bool) :
    t.collapse.eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | branch j l r ihl ihr =>
    rw [collapse,eval,← ihl,← ihr]
    unfold merge
    cases l.collapse <;> cases r.collapse <;> simp only [eval]
    rename_i a b
    split
    · rename_i h
      subst b
      simp [eval]
    · rfl

theorem collapse_readOnce (t : DecisionTree n) (used : List (Fin n))
    (h : t.ReadOnce used) : t.collapse.ReadOnce used := by
  induction t generalizing used with
  | leaf => trivial
  | branch j l r ihl ihr =>
    obtain ⟨hj,hl,hr⟩ := h
    have hl' := ihl _ hl
    have hr' := ihr _ hr
    rw [collapse]
    generalize l.collapse = a at hl' ⊢
    generalize r.collapse = b at hr' ⊢
    cases a <;> cases b <;> simp only [merge, ReadOnce] at *
    · split <;> simp [ReadOnce,hj]
    all_goals exact ⟨hj,hl',hr'⟩

theorem collapse_leaves_le (t : DecisionTree n) : t.collapse.leaves ≤ t.leaves := by
  induction t with
  | leaf => rfl
  | branch j l r hl hr =>
    rw [collapse,leaves]
    exact (merge_leaves_le j _ _).trans (Nat.add_le_add hl hr)

theorem collapse_strict_tab_last (f : (Fin n → Bool) → Bool) (x y : Fin n → Bool)
    (js : List (Fin n)) (i : Fin n) (hi : i ∉ js)
    (hx : ∀ j ∉ js ++ [i], x j = y j)
    (hf : f y = f (flip y i)) :
    (tab f x (js ++ [i])).collapse.leaves < 2^(js ++ [i]).length := by
  induction js generalizing x with
  | nil =>
    simp only [List.nil_append, List.length_singleton, pow_one, tab, collapse, merge]
    have hu (b : Bool) : update x i b = update y i b := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simpa [update_of_ne hj] using hx j (by simp [hj])
    have h0 : update y i (y i) = y := update_eq_self i y
    have h : f (update y i false) = f (update y i true) := by
      cases hy : y i
      · rw [hy] at h0
        simpa [flip,hy,h0] using hf
      · rw [hy] at h0
        simpa [flip,hy,h0] using hf.symm
    simp [hu,h,leaves]
  | cons j js ih =>
    have htail : i ∉ js := fun h => hi (List.mem_cons_of_mem _ h)
    have hnew : ∀ k ∉ js ++ [i], update x j (y j) k = y k := by
      intro k hk
      by_cases hj : k = j
      · subst k
        simp
      · exact (update_of_ne hj _ _).trans (hx k (by simpa [hj] using hk))
    have hstrict := ih (update x j (y j)) htail hnew
    have hlf := collapse_leaves_le (tab f (update x j false) (js ++ [i]))
    have hrf := collapse_leaves_le (tab f (update x j true) (js ++ [i]))
    rw [tab_leaves] at hlf hrf
    simp only [List.cons_append, List.length_cons, pow_succ, tab, collapse]
    have hb := merge_leaves_le j (tab f (update x j false) (js ++ [i])).collapse
      (tab f (update x j true) (js ++ [i])).collapse
    cases hy : y j <;> rw [hy] at hstrict <;> omega

theorem exists_represents_le_pow (f : (Fin n → Bool) → Bool) :
    ∃ t : DecisionTree n, t.Represents f ∧ t.leaves ≤ 2^n := by
  let js := (Finset.univ : Finset (Fin n)).toList
  let x : Fin n → Bool := fun _ => false
  have hlen : js.length = n := by simp [js]
  have hnodup : js.Nodup := Finset.nodup_toList _
  refine ⟨tab f x js, ⟨tab_readOnce f x js [] hnodup (by simp),?_⟩,?_⟩
  · intro y
    apply tab_eval_of_agree
    simp [js]
  · rw [tab_leaves,hlen]

theorem exists_represents_lt_pow_of_mono (f : (Fin n → Bool) → Bool)
    (y : Fin n → Bool) (i : Fin n) (hf : f y = f (flip y i)) :
    ∃ t : DecisionTree n, t.Represents f ∧ t.leaves < 2^n := by
  let js := ((Finset.univ : Finset (Fin n)).erase i).toList
  have hi : i ∉ js := by simp [js]
  have hcover (j : Fin n) : j ∈ js ++ [i] := by
    by_cases h : j = i <;> simp [js,h]
  have hn : (js ++ [i]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _,by simp,?_⟩
    intro a ha b hb e
    have hbi : b = i := List.mem_singleton.mp hb
    exact hi ((e.trans hbi) ▸ ha)
  have hl : (js ++ [i]).length = n := by
    simp only [List.length_append,List.length_singleton,js,Finset.length_toList]
    rw [Finset.card_erase_add_one (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  refine ⟨(tab f y (js ++ [i])).collapse, ⟨?_,?_⟩,?_⟩
  · exact collapse_readOnce _ [] (tab_readOnce f y _ [] hn (by simp))
  · intro x
    rw [collapse_eval]
    exact tab_eval_of_agree f y x _ (fun j h => (h (hcover j)).elim)
  · simpa only [hl] using collapse_strict_tab_last f y y js i hi (fun _ _ => rfl) hf

theorem full_min_iff_flips {f : (Fin n → Bool) → Bool} {D : ℕ} (hD : IsMinSize f D) :
    D+1 = 2^n ↔ ∀ x i, f x ≠ f (flip x i) := by
  constructor
  · intro h x i he
    obtain ⟨t,ht,hlt⟩ := exists_represents_lt_pow_of_mono f x i he
    have hh := hD.2 t ht
    have hk := t.internalNodes_add_one_eq_leaves
    omega
  · intro hf
    obtain ⟨t,ht,he⟩ := hD.1
    have hl := full_of_all_flips ht hf
    have htl := t.internalNodes_add_one_eq_leaves
    obtain ⟨u,hu,hle⟩ := exists_represents_le_pow f
    have hh := hD.2 u hu
    have hul := u.internalNodes_add_one_eq_leaves
    omega

def support (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

def oddParity (x : Fin n → Bool) : Bool := decide ((support x).card % 2 = 1)

theorem support_flip_true (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    support (flip x i) = (support x).erase i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [support,flip,hi]
  · simp [support,flip,hj]

theorem support_flip_false (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    support (flip x i) = insert i (support x) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [support,flip,hi]
  · simp [support,flip,hj]

theorem oddParity_flips (x : Fin n → Bool) (i : Fin n) :
    oddParity x ≠ oddParity (flip x i) := by
  have hc : (support x).card+1 = (support (flip x i)).card ∨
      (support (flip x i)).card+1 = (support x).card := by
    cases hi : x i
    · left
      rw [support_flip_false x i hi, Finset.card_insert_of_notMem (by simp [support,hi])]
    · right
      rw [support_flip_true x i hi, Finset.card_erase_add_one (by simp [support,hi])]
  unfold oddParity
  intro he
  have hiff : (support x).card % 2 = 1 ↔ (support (flip x i)).card % 2 = 1 := by
    simpa only [decide_eq_decide] using he
  rcases hc with h | h <;> omega

theorem eq_of_all_flips_same_origin (f g : (Fin n → Bool) → Bool)
    (hf : ∀ x i, f x ≠ f (flip x i)) (hg : ∀ x i, g x ≠ g (flip x i))
    (h0 : f (fun _ => false) = g (fun _ => false)) (x : Fin n → Bool) :
    f x = g x := by
  by_cases he : support x = ∅
  · have hx : x = fun _ => false := by
      funext j
      have hn : j ∉ support x := by simp [he]
      simpa [support] using hn
    rwa [hx]
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hx : x i = true := by simpa [support] using hi
    have hrank : (support (flip x i)).card < (support x).card := by
      rw [support_flip_true x i hx]
      exact Finset.card_erase_lt_of_mem hi
    have h := eq_of_all_flips_same_origin f g hf hg h0 (flip x i)
    have ha := hf x i
    have hb := hg x i
    have opposite (a b : Bool) (hne : a ≠ b) : a = !b := by
      cases a <;> cases b <;> simp_all
    exact (opposite _ _ ha).trans ((congrArg Bool.not h).trans (opposite _ _ hb).symm)
termination_by (support x).card

theorem all_flips_iff_parity_or_complement (f : (Fin n → Bool) → Bool) :
    (∀ x i, f x ≠ f (flip x i)) ↔
    f = oddParity ∨ f = fun x => !oddParity x := by
  constructor
  · intro hf
    have hpar : oddParity (fun _ : Fin n => false) = false := by
      simp [oddParity,support]
    cases h : f (fun _ => false)
    · exact Or.inl (funext (eq_of_all_flips_same_origin f oddParity hf oddParity_flips (h.trans hpar.symm)))
    · refine Or.inr (funext (eq_of_all_flips_same_origin f (fun x => !oddParity x) hf ?_ ?_))
      · intro x i
        exact fun he => oddParity_flips x i (by simpa using congrArg Bool.not he)
      · simp [h,hpar]
  · rintro (rfl | rfl) x i
    · exact oddParity_flips x i
    · exact fun he => oddParity_flips x i (by simpa using congrArg Bool.not he)

theorem full_min_iff_parity_or_complement {f : (Fin n → Bool) → Bool} {D : ℕ}
    (hD : IsMinSize f D) :
    D+1 = 2^n ↔ f = oddParity ∨ f = fun x => !oddParity x :=
  (full_min_iff_flips hD).trans (all_flips_iff_parity_or_complement f)

theorem min_add_one_le_pow {f : (Fin n → Bool) → Bool} {D : ℕ} (hD : IsMinSize f D) :
    D+1 ≤ 2^n := by
  obtain ⟨u,hu,hle⟩ := exists_represents_le_pow f
  have hh := hD.2 u hu
  have hul := u.internalNodes_add_one_eq_leaves
  omega

theorem large_budget_ratio_bound {f : (Fin n → Bool) → Bool} {D B : ℕ}
    (hD : IsMinSize f D) (hn : 0 < n) (hB : 2*n-1 ≤ B) :
    (D:ℚ)/(B:ℚ) ≤ ((2:ℚ)^n-1)/(2*(n:ℚ)-1) := by
  have hx : (D:ℚ) + 1 ≤ (2:ℚ)^n := by exact_mod_cast min_add_one_le_pow hD
  have hnQ : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hBQ : 2*(n:ℚ)-1 ≤ B := by
    have he : 2*n ≤ B+1 := by omega
    have heQ : 2*(n:ℚ) ≤ (B:ℚ)+1 := by exact_mod_cast he
    linarith
  have hd0 : (0:ℚ) ≤ D := by positivity
  have hp : 0 ≤ (2:ℚ)^n-1 := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right (show (D:ℚ) ≤ (2:ℚ)^n-1 by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left hBQ hp)

theorem large_budget_equality_iff {f : (Fin n → Bool) → Bool} {D B : ℕ}
    (hD : IsMinSize f D) (hn : 0 < n) (hB : 2*n-1 ≤ B) :
    (D:ℚ)/(B:ℚ) = ((2:ℚ)^n-1)/(2*(n:ℚ)-1) ↔
      B = 2*n-1 ∧ (f = oddParity ∨ f = fun x => !oddParity x) := by
  have hx : (D:ℚ) + 1 ≤ (2:ℚ)^n := by exact_mod_cast min_add_one_le_pow hD
  have hnQ : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (1:ℚ) < (2:ℚ)^n := one_lt_pow₀ (by norm_num) (by omega)
  have hd0 : 0 ≤ (D:ℚ) := by positivity
  have hBQ : 2*(n:ℚ)-1 ≤ B := by
    have he : 2*n ≤ B+1 := by omega
    have heQ : 2*(n:ℚ) ≤ (B:ℚ)+1 := by exact_mod_cast he
    linarith
  have hp2 : 0 < 2*(n:ℚ)-1 := by linarith
  have hpB : 0 < (B:ℚ) := hp2.trans_le hBQ
  rw [div_eq_div_iff (ne_of_gt hpB) (ne_of_gt hp2)]
  constructor
  · intro he
    have hs : (D:ℚ)*(2*(n:ℚ)-1) ≤ ((2:ℚ)^n-1)*(2*(n:ℚ)-1) :=
      mul_le_mul_of_nonneg_right (by linarith) hp2.le
    have hB_eq : (B:ℚ) = 2*(n:ℚ)-1 := by
      by_contra! hh
      have hgt := lt_of_le_of_ne hBQ (Ne.symm hh)
      have hlt := mul_lt_mul_of_pos_left hgt (show 0 < (2:ℚ)^n-1 by linarith)
      linarith
    have hD_eq : (D:ℚ)+1 = (2:ℚ)^n := by
      rw [hB_eq] at he
      have hh := mul_right_cancel₀ (ne_of_gt hp2) he
      linarith
    have hN : B+1 = 2*n := by
      have hh : (B:ℚ)+1 = 2*(n:ℚ) := by linarith
      exact_mod_cast hh
    exact ⟨by omega, (full_min_iff_parity_or_complement hD).1 (by exact_mod_cast hD_eq)⟩
  · rintro ⟨hb,hf⟩
    have hN : B + 1 = 2*n := by omega
    have hNQ : (B:ℚ)+1 = 2*(n:ℚ) := by exact_mod_cast hN
    have hD_eq : (D:ℚ)+1 = (2:ℚ)^n := by
      exact_mod_cast (full_min_iff_parity_or_complement hD).2 hf
    rw [show (B:ℚ) = 2*(n:ℚ)-1 by linarith,show (D:ℚ) = (2:ℚ)^n-1 by linarith]

#print axioms exists_represents_lt_pow_of_mono
#print axioms full_min_iff_parity_or_complement
#print axioms large_budget_ratio_bound
#print axioms large_budget_equality_iff

end O1Unfolding.DecisionTree

