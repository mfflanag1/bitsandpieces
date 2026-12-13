import O1Unfolding
namespace O1Unfolding.RankedBDD
open O1PathCounts
variable {n : ℕ} {V : Type*} (g : RankedBDD n V)

inductive Reachable (root : V) : V → Prop
  | root : Reachable root root
  | low {v i l r} : Reachable root v → g.label v = .branch i l r → Reachable root l
  | high {v i l r} : Reachable root v → g.label v = .branch i l r → Reachable root r

def Essential (v : V) (i : Fin n) : Prop :=
  ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧ g.eval x v ≠ g.eval y v

theorem eval_eq_of_missing (g : RankedBDD n V) (root v : V) (hv : g.Reachable root v) (i : Fin n)
    (hm : ∀ u, g.Reachable root u → ∀ l r, g.label u ≠ .branch i l r)
    (x y : Fin n → Bool) (hxy : ∀ j, j ≠ i → x j = y j) :
    g.eval x v = g.eval y v := by
  cases h : g.label v with
  | terminal b => rw [eval, eval, h]
  | branch j l r =>
    have hlt := g.childRank v j l r h
    have hne : j ≠ i := fun e => hm v hv l r (e ▸ h)
    rw [eval, eval, h]
    change (if x j then g.eval x r else g.eval x l) = (if y j then g.eval y r else g.eval y l)
    rw [hxy j hne]
    split
    · exact g.eval_eq_of_missing root r (.high hv h) i hm x y hxy
    · exact g.eval_eq_of_missing root l (.low hv h) i hm x y hxy
termination_by g.rank v
decreasing_by all_goals first | exact hlt.1 | exact hlt.2

theorem queried_of_essential {root : V} {i : Fin n} (he : g.Essential root i) :
    ∃ v, g.Reachable root v ∧ ∃ l r, g.label v = .branch i l r := by
  obtain ⟨x,y,hxy,hne⟩ := he
  by_contra! h
  exact hne (g.eval_eq_of_missing root root .root i h x y hxy)

theorem root_is_lesser (ho : g.Ordered) {root : V} {i : Fin n} {l r : V}
    (hroot : g.label root = .branch i l r) {v : V} (hv : g.Reachable root v) :
    ∀ j a b, g.label v = .branch j a b → v = root ∨ i.val < j.val := by
  induction hv with
  | root => exact fun _ _ _ _ => Or.inl rfl
  | @low v k a b hv h ih =>
    intro j c d hj
    have hh := ho v k a b h a (Or.inl rfl) j c d hj
    rcases ih k a b h with e | he
    · subst v
      have ee := hroot.symm.trans h
      injection ee with ei
      exact Or.inr (ei ▸ hh)
    · exact Or.inr (he.trans hh)
  | @high v k a b hv h ih =>
    intro j c d hj
    have hh := ho v k a b h b (Or.inr rfl) j c d hj
    rcases ih k a b h with e | he
    · subst v
      have ee := hroot.symm.trans h
      injection ee with ei
      exact Or.inr (ei ▸ hh)
    · exact Or.inr (he.trans hh)

noncomputable def level [Fintype V] (root : V) (k : ℕ) : List V := by
  classical
  exact (Finset.univ.filter fun v => g.Reachable root v ∧
    ∃ i : Fin n, i.val = k ∧ ∃ l r, g.label v = .branch i l r).toList

theorem mem_level [Fintype V] {root : V} {k : ℕ} {v : V} :
    v ∈ g.level root k ↔ g.Reachable root v ∧
    ∃ i : Fin n, i.val = k ∧ ∃ l r, g.label v = .branch i l r := by
  classical
  simp [level]

noncomputable def descendingLayers (g : RankedBDD n V) [Fintype V] (root : V) (base : ℕ) : ℕ → List (List V)
  | 0 => []
  | m+1 => g.level root (base+m) :: g.descendingLayers root base m

@[simp] theorem descendingLayers_length [Fintype V] (root : V) (base m : ℕ) :
    (g.descendingLayers root base m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [descendingLayers, ih]

theorem sweptPool_preserve {pool : List V} {ls : List (List V)} {v : V}
    (h : v ∈ pool) : v ∈ sweptPool pool ls := by
  induction ls generalizing pool with
  | nil => exact h
  | cons L ls ih => exact ih (List.mem_append_right _ h)

theorem sweptPool_level [Fintype V] (root : V) (base m k : ℕ) (pool : List V) (v : V)
    (hl : v ∈ g.level root k) (hb : base ≤ k) (ht : k < base+m) :
    v ∈ sweptPool pool (g.descendingLayers root base m) := by
  induction m generalizing pool with
  | zero => omega
  | succ m ih =>
    rw [descendingLayers,sweptPool]
    by_cases h : k = base+m
    · subst k
      exact sweptPool_preserve (List.mem_append_left _ hl)
    · apply ih
      omega

section Schedule
variable [Fintype V] {root : V}

/-- Distinct children and canonical terminals are the only reduction facts the sweep uses. -/
structure ReducedForSweep (t0 t1 : V) : Prop where
  false_label : g.label t0 = .terminal false
  true_label : g.label t1 = .terminal true
  canonical : ∀ v, g.Reachable root v → ∀ b, g.label v = .terminal b →
    v = (if b then t1 else t0)
  distinct : ∀ v, g.Reachable root v → ∀ i l r, g.label v = .branch i l r → l ≠ r

omit [Fintype V] in
theorem ready_of_pool_above (ho : g.Ordered) {t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1) {pool : List V}
    (h0 : t0 ∈ pool) (h1 : t1 ∈ pool) (k : ℕ)
    (habove : ∀ v j l r, g.Reachable root v → g.label v = .branch j l r →
      k < j.val → v ∈ pool)
    {v : V} (hv : g.Reachable root v) {i : Fin n} {l r : V}
    (he : g.label v = .branch i l r) (hi : k ≤ i.val) :
    ReadyNode g.leafCount g.lowKey g.highKey pool v := by
  have inside (u : V) (hu : u = l ∨ u = r) : u ∈ pool := by
    have hreach : g.Reachable root u := by
      rcases hu with e | e
      · subst u; exact .low hv he
      · subst u; exact .high hv he
    cases h : g.label u with
    | terminal b =>
      have e := hred.canonical u hreach b h
      cases b
      · simpa [e] using h0
      · simpa [e] using h1
    | branch j a b =>
      exact habove u j a b hreach h (hi.trans_lt (ho v i l r he u hu j a b h))
  exact g.readyNode_of_branch he (inside l (Or.inl rfl)) (inside r (Or.inr rfl))
    (hred.distinct v hv i l r he)

theorem descendingLayers_ready (ho : g.Ordered) {t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1)
    (he : ∀ i, g.Essential root i) (base m : ℕ) (hm : base+m ≤ n) (pool : List V)
    (h0 : t0 ∈ pool) (h1 : t1 ∈ pool)
    (habove : ∀ v j l r, g.Reachable root v → g.label v = .branch j l r →
       base+m ≤ j.val → v ∈ pool) :
    ReadyLayers g.leafCount g.lowKey g.highKey pool (g.descendingLayers root base m) := by
  induction m generalizing pool with
  | zero => exact .nil
  | succ m ih =>
    rw [descendingLayers]
    apply ReadyLayers.cons
    · let i : Fin n := ⟨base+m,by omega⟩
      obtain ⟨v,hv,l,r,hl⟩ := g.queried_of_essential (he i)
      have hm := g.mem_level.2 ⟨hv,i,rfl,l,r,hl⟩
      intro hbad
      rw [hbad] at hm
      exact List.not_mem_nil hm
    · intro v hv
      obtain ⟨hr,i,hi,l,r,hl⟩ := g.mem_level.1 hv
      exact g.ready_of_pool_above ho hred h0 h1 (base+m)
        (fun w j a b hw hj hj' => habove w j a b hw hj (by omega)) hr hl (by omega)
    · apply ih (by omega) _ (List.mem_append_right _ h0) (List.mem_append_right _ h1)
      intro v j l r hv heq hj
      by_cases eq : j.val = base+m
      · exact List.mem_append_left _ (g.mem_level.2 ⟨hv,j,eq,l,r,heq⟩)
      · exact List.mem_append_right _ (habove v j l r hv heq (by omega))

def ReachableBranch (root v : V) : Prop :=
  g.Reachable root v ∧ ∃ i l r, g.label v = .branch i l r

noncomputable def branchFinset (root : V) : Finset V := by
  classical
  exact Finset.univ.filter (g.ReachableBranch root)

noncomputable def band (root : V) (base len : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => g.Reachable root v ∧
    ∃ i : Fin n, base ≤ i.val ∧ i.val < base+len ∧ ∃ l r, g.label v = .branch i l r

theorem mem_band {base len : ℕ} {v : V} :
    v ∈ g.band root base len ↔ g.Reachable root v ∧
      ∃ i : Fin n, base ≤ i.val ∧ i.val < base+len ∧ ∃ l r, g.label v = .branch i l r := by
  classical simp [band]

open scoped Classical in
theorem band_succ (base m : ℕ) :
    g.band root base (m+1) = g.band root (base+m) 1 ∪ g.band root base m := by
  classical
  ext v
  simp only [Finset.mem_union, g.mem_band]
  constructor
  · rintro ⟨hv,i,hb,ht,l,r,he⟩
    by_cases hh : i.val < base+m
    · exact Or.inr ⟨hv,i,hb,hh,l,r,he⟩
    · exact Or.inl ⟨hv,i,by omega,by omega,l,r,he⟩
  · rintro (⟨hv,i,hb,ht,l,r,he⟩ | ⟨hv,i,hb,ht,l,r,he⟩)
    · exact ⟨hv,i,by omega,by omega,l,r,he⟩
    · exact ⟨hv,i,hb,by omega,l,r,he⟩

theorem band_disjoint (base m : ℕ) :
    Disjoint (g.band root (base+m) 1) (g.band root base m) := by
  classical
  rw [Finset.disjoint_left]
  intro v hh hl
  obtain ⟨_,i,hb,_,l,r,he⟩ := g.mem_band.1 hh
  obtain ⟨_,j,_,ht,a,b,hj⟩ := g.mem_band.1 hl
  have e := he.symm.trans hj
  injection e with ei
  subst j
  omega

theorem level_length (k : ℕ) : (g.level root k).length = (g.band root k 1).card := by
  classical
  unfold level
  rw [Finset.length_toList]
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,g.mem_band]
  constructor
  · rintro ⟨hv,i,hi,l,r,he⟩
    exact ⟨hv,i,by omega,by omega,l,r,he⟩
  · rintro ⟨hv,i,hb,ht,l,r,he⟩
    exact ⟨hv,i,by omega,l,r,he⟩

theorem descendingLayers_budget (base m : ℕ) :
    layerBudget (g.descendingLayers root base m) = (g.band root base m).card := by
  classical
  induction m with
  | zero =>
    have h : g.band root base 0 = ∅ := by
      ext v
      simp only [g.mem_band, Nat.add_zero,Finset.notMem_empty,iff_false]
      rintro ⟨_,i,hb,ht,_⟩
      omega
    simp [h,descendingLayers,layerBudget]
  | succ m ih =>
    rw [descendingLayers,layerBudget,ih,g.level_length,g.band_succ (root := root) base m,
      Finset.card_union_of_disjoint (g.band_disjoint base m)]

theorem branchFinset_eq_band : g.branchFinset root = g.band root 0 n := by
  classical
  ext v
  simp only [branchFinset,Finset.mem_filter,Finset.mem_univ,true_and,g.mem_band,
    ReachableBranch, Nat.zero_le,true_and,Nat.zero_add,Fin.is_lt]
  
omit [Fintype V] in
theorem essential_root_zero (ho : g.Ordered) (hn : 0 < n) (he : ∀ i, g.Essential root i) :
    ∃ l r, g.label root = .branch ⟨0,hn⟩ l r := by
  let z : Fin n := ⟨0,hn⟩
  cases h : g.label root with
  | terminal b =>
    obtain ⟨x,y,_,hne⟩ := he z
    rw [eval,eval,h] at hne
    exact (hne rfl).elim
  | branch i l r =>
    obtain ⟨u,hu,a,b,hl⟩ := g.queried_of_essential (he z)
    rcases g.root_is_lesser ho h hu z a b hl with e | e
    · subst u
      exact ⟨a,b,h.symm.trans hl⟩
    · exact (Nat.not_lt_zero _ e).elim

theorem band_at_zero_eq_root (ho : g.Ordered) (hn : 0 < n) (he : ∀ i, g.Essential root i) :
    g.band root 0 1 = {root} := by
  classical
  obtain ⟨l,r,hr⟩ := g.essential_root_zero ho hn he
  ext v
  simp only [g.mem_band,Finset.mem_singleton]
  constructor
  · rintro ⟨hv,i,_,hi,a,b,h⟩
    rcases g.root_is_lesser ho hr hv i a b h with e | e
    · exact e
    · omega
  · rintro rfl
    exact ⟨.root,⟨0,hn⟩,by simp,by simp,l,r,hr⟩

theorem branchFinset_card (ho : g.Ordered) (hn : 0 < n) (he : ∀ i, g.Essential root i) :
    (g.branchFinset root).card = 1 + (g.band root 1 (n-1)).card := by
  classical
  let A := g.band root 0 1
  let B := g.band root 1 (n-1)
  have hA : A = {root} := g.band_at_zero_eq_root ho hn he
  have hB : g.branchFinset root = A ∪ B := by
    rw [g.branchFinset_eq_band]
    ext v
    simp only [A,B,Finset.mem_union,g.mem_band]
    constructor
    · rintro ⟨hv,i,hb,ht,l,r,h⟩
      by_cases hh : i.val = 0
      · exact Or.inl ⟨hv,i,hb,by omega,l,r,h⟩
      · exact Or.inr ⟨hv,i,by omega,by omega,l,r,h⟩
    · rintro (⟨hv,i,hb,ht,l,r,h⟩ | ⟨hv,i,hb,ht,l,r,h⟩)
      · exact ⟨hv,i,hb,by omega,l,r,h⟩
      · exact ⟨hv,i,by omega,by omega,l,r,h⟩
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨_,i,_,hi,l,r,h⟩ := g.mem_band.1 hv
    obtain ⟨_,j,hj,_,a,b,hh⟩ := g.mem_band.1 hw
    have e := h.symm.trans hh
    injection e with e'
    subst j
    omega
  rw [hB,Finset.card_union_of_disjoint hD,hA,Finset.card_singleton]

noncomputable def certifiedSweepOfEssential (ho : g.Ordered) {t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1) (hn : 0 < n)
    (he : ∀ i, g.Essential root i) : CertifiedSweep g root where
  terminalFalse := t0
  terminalTrue := t1
  false_label := hred.false_label
  true_label := hred.true_label
  layers := g.descendingLayers root 1 (n-1)
  ready := g.descendingLayers_ready ho hred he 1 (n-1) (by omega) _
    (by simp) (by simp) (fun _ j _ _ _ _ hj => by have := j.isLt; omega)
  rootReady := by
    obtain ⟨l,r,hr⟩ := g.essential_root_zero ho hn he
    refine g.ready_of_pool_above ho hred ?_ ?_ 0 ?_ .root hr (Nat.zero_le _) 
    · exact sweptPool_preserve (by simp)
    · exact sweptPool_preserve (by simp)
    · intro v j a b hv hj hi
      exact g.sweptPool_level root 1 (n-1) j.val _ v
        (g.mem_level.2 ⟨hv,j,rfl,a,b,hj⟩) (by omega) (by have := j.isLt; omega)

theorem small_budget_strict_reachable (ho : g.Ordered) {t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1) (hn : 4 ≤ n)
    (he : ∀ i, g.Essential root i) (hB : (g.branchFinset root).card ≤ 2*n-2)
    {D : ℕ} (hD : DecisionTree.IsMinSize (fun x => g.eval x root) D) :
    (D:ℚ)/((g.branchFinset root).card:ℚ) < ((2:ℚ)^n-1)/(2*(n:ℚ)-1) := by
  let S := g.certifiedSweepOfEssential ho hred (by omega) he
  have hlen : S.layers.length+1 = n := by
    change (g.descendingLayers root 1 (n-1)).length+1 = n
    rw [descendingLayers_length]
    omega
  have hbud : 1+layerBudget S.layers = (g.branchFinset root).card := by
    change 1+layerBudget (g.descendingLayers root 1 (n-1)) = _
    rw [descendingLayers_budget, g.branchFinset_card ho (by omega) he]
  have hs := g.small_budget_strict ho root S (by omega) (by omega) hD
  have hlenQ : (S.layers.length:ℚ)+1 = (n:ℚ) := by exact_mod_cast hlen
  have hbudQ : 1+(layerBudget S.layers:ℚ) = ((g.branchFinset root).card:ℚ) := by
    exact_mod_cast hbud
  rwa [hlen,hlenQ,hbudQ] at hs

end Schedule
#print axioms eval_eq_of_missing
#print axioms descendingLayers_ready
#print axioms branchFinset_card
#print axioms certifiedSweepOfEssential
#print axioms small_budget_strict_reachable
end O1Unfolding.RankedBDD

