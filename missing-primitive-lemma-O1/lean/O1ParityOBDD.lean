import O1ParityLargeBudget
import O1ReachableSweep

namespace O1Unfolding.RankedBDD

open O1PathCounts
open Function

variable {n : ℕ} {V : Type*}

theorem eval_agree_above (g : RankedBDD n V) (ho : g.Ordered) (v : V) (k : ℕ)
    (hindex : ∀ j l r, g.label v = .branch j l r → k ≤ j.val)
    (x y : Fin n → Bool) (hxy : ∀ j, k ≤ j.val → x j = y j) :
    g.eval x v = g.eval y v := by
  cases h : g.label v with
  | terminal b => rw [eval,eval,h]
  | branch j l r =>
    have hlt := g.childRank v j l r h
    have hk := hindex j l r h
    rw [eval,eval,h]
    change (if x j then g.eval x r else g.eval x l) = (if y j then g.eval y r else g.eval y l)
    rw [hxy j hk]
    split
    · exact g.eval_agree_above ho r k (fun i a b hi =>
        hk.trans (ho v j l r h r (.inr rfl) i a b hi).le) x y hxy
    · exact g.eval_agree_above ho l k (fun i a b hi =>
        hk.trans (ho v j l r h l (.inl rfl) i a b hi).le) x y hxy
termination_by g.rank v
decreasing_by all_goals first | exact hlt.1 | exact hlt.2

def AllEdgesFlip (g : RankedBDD n V) (root : V) : Prop :=
  ∀ x i, g.eval x root ≠ g.eval (DecisionTree.flip x i) root

def ResidualAt (g : RankedBDD n V) (root v : V) (x : Fin n → Bool) (k : ℕ) : Prop :=
  ∀ y, (∀ j : Fin n, j.val < k → y j = x j) → g.eval y v = g.eval y root

theorem label_at_residual (g : RankedBDD n V) (ho : g.Ordered) {root v : V}
    (hf : g.AllEdgesFlip root) (x : Fin n → Bool) (i : Fin n)
    (hv : g.ResidualAt root v x i.val)
    (hindex : ∀ j l r, g.label v = .branch j l r → i.val ≤ j.val) :
    ∃ l r, g.label v = .branch i l r := by
  by_contra! hnot
  have hb : ∀ j l r, g.label v = .branch j l r → i.val+1 ≤ j.val := by
    intro j l r hj
    have hk := hindex j l r hj
    have hn : j.val ≠ i.val := by
      intro he
      obtain rfl : j = i := Fin.ext he
      exact hnot l r hj
    omega
  have he := g.eval_agree_above ho v (i.val+1) hb x (DecisionTree.flip x i) (by
    intro j hj
    have hne : j ≠ i := fun e => by subst j; omega
    simp [DecisionTree.flip,hne])
  apply hf x i
  rw [← hv x (by simp), ← hv (DecisionTree.flip x i) (by
    intro j hj
    have hne : j ≠ i := fun e => by subst j; omega
    simp [DecisionTree.flip,hne])]
  exact he

theorem residual_on_each_level (g : RankedBDD n V) (ho : g.Ordered) {root : V}
    (hf : g.AllEdgesFlip root) (x : Fin n → Bool) (k : ℕ) (hk : k < n) :
    ∃ v, g.Reachable root v ∧ g.ResidualAt root v x k ∧
      ∃ l r, g.label v = .branch ⟨k,hk⟩ l r := by
  induction k with
  | zero =>
    exact ⟨root,.root,fun _ _ => rfl,
      g.label_at_residual ho hf x ⟨0,hk⟩ (fun _ _ => rfl) (by simp)⟩
  | succ k ih =>
    obtain ⟨v,hv,hfit,l,r,hl⟩ := ih (by omega)
    let i : Fin n := ⟨k,by omega⟩
    have hi : g.label v = .branch i l r := hl
    have make (u : V) (he : u = if x i then r else l) :
        ∃ v, g.Reachable root v ∧ g.ResidualAt root v x (k+1) ∧
          ∃ a b, g.label v = .branch ⟨k+1,hk⟩ a b := by
      have hc : u = l ∨ u = r := by
        split at he <;> aesop
      have hr : g.Reachable root u := by
        rcases hc with rfl | rfl
        · exact .low hv hi
        · exact .high hv hi
      have hh : g.ResidualAt root u x (k+1) := by
        intro y hy
        have hx := hfit y (fun j hj => hy j (by omega))
        have hyd : y i = x i := hy i (by simp [i])
        rw [eval,hi] at hx
        change (if y i then g.eval y r else g.eval y l) = g.eval y root at hx
        rw [hyd] at hx
        rw [he]
        split <;> simpa [*] using hx
      exact ⟨u,hr,hh,g.label_at_residual ho hf x ⟨k+1,hk⟩ hh
        (fun j a b hj => ho v i l r hi u hc j a b hj)⟩
    exact make _ rfl


theorem width_two_of_parity [Fintype V] (g : RankedBDD n V) (ho : g.Ordered) {root : V}
    (hf : g.AllEdgesFlip root) (k : ℕ) (hk : k < n) (hpos : 0 < k) :
    2 ≤ (g.level root k).length := by
  classical
  let x : Fin n → Bool := fun _ => false
  let z : Fin n := ⟨0,by omega⟩
  let y := DecisionTree.flip x z
  obtain ⟨a,ha,hra,l,r,hl⟩ := g.residual_on_each_level ho hf x k hk
  obtain ⟨b,hb,hrb,u,v,hu⟩ := g.residual_on_each_level ho hf y k hk
  have hne : a ≠ b := by
    intro e
    subst b
    have hagree := g.eval_agree_above ho a k (fun j w w' hj => by
      have ee := hl.symm.trans hj
      injection ee with ee
      subst j
      rfl) x y (by
        intro j hj
        have hn : j ≠ z := fun e => by subst j; simp [z] at hj; omega
        simp [y,DecisionTree.flip,hn])
    rw [hra x (by simp),hrb y (by simp)] at hagree
    exact hf x z hagree
  have hmemA := (g.mem_band (root := root) (base := k) (len := 1)).2
    ⟨ha,⟨k,hk⟩,by simp,by simp,l,r,hl⟩
  have hmemB := (g.mem_band (root := root) (base := k) (len := 1)).2
    ⟨hb,⟨k,hk⟩,by simp,by simp,u,v,hu⟩
  rw [g.level_length]
  have hsub : ({a,b} : Finset V) ⊆ g.band root k 1 := by
    intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hh := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem (show a ∉ ({b} : Finset V) by simpa)] using hh

theorem branches_ge_of_allFlips [Fintype V] (g : RankedBDD n V) (ho : g.Ordered) {root : V}
    (hf : g.AllEdgesFlip root) (hn : 0 < n) :
    2*n-1 ≤ (g.branchFinset root).card := by
  have he (i : Fin n) : g.Essential root i := by
    let x : Fin n → Bool := fun _ => false
    exact ⟨x,DecisionTree.flip x i,fun j hj => by simp [DecisionTree.flip,hj],hf x i⟩
  have hb (m : ℕ) (hm : 1+m ≤ n) : 2*m ≤ layerBudget (g.descendingLayers root 1 m) := by
    induction m with
    | zero => simp [descendingLayers,layerBudget]
    | succ m ih =>
      rw [descendingLayers,layerBudget]
      have htwo := g.width_two_of_parity ho hf (1+m) (by omega) (by omega)
      have hrest := ih (by omega)
      omega
  have h := hb (n-1) (by omega)
  rw [g.descendingLayers_budget] at h
  rw [g.branchFinset_card ho hn he]
  omega

theorem branches_ge_of_parity [Fintype V] (g : RankedBDD n V) (ho : g.Ordered) {root : V}
    (hf : (fun x => g.eval x root) = DecisionTree.oddParity ∨
      (fun x => g.eval x root) = (fun x => !DecisionTree.oddParity x)) (hn : 0 < n) :
    2*n-1 ≤ (g.branchFinset root).card :=
  g.branches_ge_of_allFlips ho
    ((DecisionTree.all_flips_iff_parity_or_complement (fun x => g.eval x root)).2 hf) hn


namespace ParityWitness

abbrev Key (n : ℕ) := Bool ⊕ (Fin n × Bool)

def advance (i : Fin n) (b : Bool) : Key n :=
  if h : i.val+1 < n then .inr (⟨i.val+1,h⟩,b) else .inl b

def nodeLabel : Key n → Label n (Key n)
  | .inl b => .terminal b
  | .inr (i,b) => .branch i (advance i b) (advance i (!b))

def nodeRank : Key n → ℕ
  | .inl _ => 0
  | .inr (i,_) => n-i.val

theorem advance_rank (i : Fin n) (b : Bool) : nodeRank (advance i b) < n-i.val := by
  unfold advance
  split <;> simp only [nodeRank] <;> have := i.isLt <;> omega

def diagram (n : ℕ) : RankedBDD n (Key n) where
  label := nodeLabel
  rank := nodeRank
  childRank := by
    intro v i l r h
    rcases v with b | ⟨j,b⟩
    · cases h
    · have hh : nodeLabel (.inr (j,b)) = Label.branch i l r := h
      simp only [nodeLabel,Label.branch.injEq] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      exact ⟨advance_rank _ _,advance_rank _ _⟩

theorem ordered (n : ℕ) : (diagram n).Ordered := by
  intro v i l r h w hw j a b hj
  rcases v with c | ⟨k,c⟩
  · cases h
  · change Label.branch k (advance k c) (advance k (!c)) = Label.branch i l r at h
    simp only [Label.branch.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have haux (e : Bool) (he : w = advance k e) : k.val < j.val := by
      rw [he] at hj
      change nodeLabel (advance k e) = _ at hj
      unfold advance at hj
      split at hj
      · simp only [nodeLabel,Label.branch.injEq] at hj
        have e := congrArg Fin.val hj.1
        simp at e
        omega
      · cases hj
    rcases hw with e | e
    · exact haux _ e
    · exact haux _ e

def tail (x : Fin n → Bool) (k : ℕ) : Finset (Fin n) :=
  (DecisionTree.support x).filter fun i => k ≤ i.val

theorem tail_zero (x : Fin n → Bool) : tail x 0 = DecisionTree.support x := by
  ext i
  simp [tail]

theorem tail_end (x : Fin n → Bool) {k : ℕ} (hk : n ≤ k) : tail x k = ∅ := by
  ext i
  have h := i.isLt
  simp only [tail,Finset.mem_filter, Finset.notMem_empty,iff_false]
  omega

theorem tail_step (x : Fin n → Bool) (i : Fin n) :
    tail x i.val = if x i then insert i (tail x (i.val+1)) else tail x (i.val+1) := by
  ext j
  have hnat : i.val ≤ j.val ↔ j = i ∨ i.val+1 ≤ j.val := by
    constructor
    · intro h
      by_cases he : j.val = i.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | h) <;> omega
  by_cases he : j = i
  · subst j
    cases hx : x i <;> simp [tail,DecisionTree.support,hx]
  · have hh : i ≤ j ↔ i < j := ⟨fun h => lt_of_le_of_ne h (Ne.symm he),le_of_lt⟩
    cases hx : x i <;> simp [tail,he,hh]

theorem tail_count_step (x : Fin n → Bool) (i : Fin n) :
    (tail x i.val).card = (tail x (i.val+1)).card + (if x i then 1 else 0) := by
  rw [tail_step]
  cases hx : x i
  · simp
  · simp only [if_true]
    apply Finset.card_insert_of_notMem
    simp [tail]

def expected (x : Fin n → Bool) (k : ℕ) (b : Bool) : Bool :=
  Bool.xor b (decide ((tail x k).card % 2 = 1))

theorem expected_end (x : Fin n → Bool) {k : ℕ} (hk : n ≤ k) (b : Bool) :
    expected x k b = b := by simp [expected,tail_end x hk]

theorem expected_step (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    expected x i.val b = expected x (i.val+1) (if x i then !b else b) := by
  unfold expected
  rw [tail_count_step]
  cases hx : x i
  · simp
  · simp only [if_true]
    have h : decide (((tail x (i.val+1)).card+1) % 2 = 1) =
        !(decide ((tail x (i.val+1)).card % 2 = 1)) := by
      by_cases h : (tail x (i.val+1)).card % 2 = 1
      · have q : ¬ ((tail x (i.val+1)).card+1) % 2 = 1 := by omega
        simp [h,q]
      · have q : ((tail x (i.val+1)).card+1) % 2 = 1 := by omega
        simp [h,q]
    rw [h]
    cases b <;> cases decide ((tail x (i.val+1)).card % 2 = 1) <;> decide

theorem eval_matches (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (diagram n).eval x (.inr (i,b)) = expected x i.val b := by
  rw [RankedBDD.eval]
  change (if x i then (diagram n).eval x (advance i (!b)) else
    (diagram n).eval x (advance i b)) = expected x i.val b
  rw [expected_step]
  have aux (c : Bool) : (diagram n).eval x (advance i c) = expected x (i.val+1) c := by
    unfold advance
    split
    · rename_i h
      exact eval_matches x ⟨i.val+1,h⟩ c
    · rename_i h
      rw [expected_end x (by omega), RankedBDD.eval]
      rfl
  rw [aux,aux]
  cases x i <;> rfl
termination_by n-i.val

def root (hn : 0 < n) (b : Bool) : Key n := .inr (⟨0,hn⟩,b)

theorem root_parity (hn : 0 < n) :
    (fun x => (diagram n).eval x (root hn false)) = DecisionTree.oddParity := by
  funext x
  simp [root,eval_matches,expected,tail_zero,DecisionTree.oddParity]

theorem root_complement (hn : 0 < n) :
    (fun x => (diagram n).eval x (root hn true)) = (fun x => !DecisionTree.oddParity x) := by
  funext x
  simp [root,eval_matches,expected,tail_zero,DecisionTree.oddParity]


theorem advance_injective (i : Fin n) : Function.Injective (advance i) := by
  intro a b h
  unfold advance at h
  split at h
  · exact (Prod.mk.inj (Sum.inr.inj h)).2
  · exact Sum.inl.inj h

theorem label_injective : Function.Injective (@nodeLabel n) := by
  intro u v h
  rcases u with a | ⟨i,a⟩ <;> rcases v with b | ⟨j,b⟩
  · simp [nodeLabel] at h
    congr
  · cases h
  · cases h
  · simp only [nodeLabel,Label.branch.injEq] at h
    obtain ⟨rfl,hl,_⟩ := h
    obtain rfl : a = b := advance_injective i hl
    rfl

theorem reduced (hn : 0 < n) (b : Bool) :
    (diagram n).ReducedForSweep (root := root hn b) (.inl false) (.inl true) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro v _ c h
    apply label_injective
    cases c <;> exact h
  · intro v _ i l r h hl
    cases v with
    | inl _ => cases h
    | inr a =>
      obtain ⟨j,c⟩ := a
      change Label.branch j (advance j c) (advance j (!c)) = Label.branch i l r at h
      simp only [Label.branch.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have hh := advance_injective j hl
      cases c <;> contradiction

theorem width_at_most_two (hn : 0 < n) (b : Bool) (k : ℕ) (hk : k < n) :
    ((diagram n).level (root hn b) k).length ≤ 2 := by
  classical
  let g := diagram n
  let j : Fin n := ⟨k,hk⟩
  let A : Finset (Key n) := {.inr (j,false),.inr (j,true)}
  have hsub : g.band (root hn b) k 1 ⊆ A := by
    intro v hv
    obtain ⟨_,i,hi,hi',l,r,h⟩ := g.mem_band.1 hv
    have hj : i = j := Fin.ext (show i.val = k by omega)
    subst i
    rcases v with c | ⟨i,c⟩
    · cases h
    · change Label.branch i (advance i c) (advance i (!c)) = Label.branch j l r at h
      simp only [Label.branch.injEq] at h
      obtain ⟨rfl,_,_⟩ := h
      cases c <;> simp [A]
  rw [g.level_length]
  have ha : A.card = 2 := by simp [A,Finset.card_insert_of_notMem]
  exact (Finset.card_le_card hsub).trans_eq ha

theorem exact_size (hn : 0 < n) (b : Bool) :
    ((diagram n).branchFinset (root hn b)).card = 2*n-1 := by
  let g := diagram n
  have hf : (fun x => g.eval x (root hn b)) = DecisionTree.oddParity ∨
      (fun x => g.eval x (root hn b)) = (fun x => !DecisionTree.oddParity x) := by
    cases b
    · exact Or.inl (root_parity hn)
    · exact Or.inr (root_complement hn)
  have hlow := g.branches_ge_of_parity (ordered n) hf hn
  have hall : g.AllEdgesFlip (root hn b) :=
    (DecisionTree.all_flips_iff_parity_or_complement _).2 hf
  have he (i : Fin n) : g.Essential (root hn b) i := by
    let x : Fin n → Bool := fun _ => false
    exact ⟨x,DecisionTree.flip x i,fun j hj => by simp [DecisionTree.flip,hj],hall x i⟩
  refine Nat.le_antisymm ?_ hlow
  have hb (m : ℕ) (hm : 1+m ≤ n) : layerBudget (g.descendingLayers (root hn b) 1 m) ≤ 2*m := by
    induction m with
    | zero => simp [descendingLayers,layerBudget]
    | succ m ih =>
      rw [descendingLayers,layerBudget]
      have htwo : (g.level (root hn b) (1+m)).length ≤ 2 := width_at_most_two hn b (1+m) (by omega)
      have hrest := ih (by omega)
      omega
  have h := hb (n-1) (by omega)
  rw [g.descendingLayers_budget] at h
  change (g.branchFinset (root hn b)).card ≤ _
  rw [g.branchFinset_card (ordered n) hn he]
  omega

end ParityWitness

theorem two_layers_small_budget {V : Type*} {g : RankedBDD 3 V} {root : V}
    (ho : g.Ordered) (S : CertifiedSweep g root) (a b : List V)
    (hls : S.layers = [a,b]) (hB : 1+layerBudget [a,b] ≤ 4) {D : ℕ}
    (hD : DecisionTree.IsMinSize (fun x => g.eval x root) D) :
    (D:ℚ)/(1+(layerBudget [a,b]:ℚ)) < 7/5 := by
  have hL := O1PathCounts.rootCount_le_sweep
    (g.leafCount_terminal S.false_label) (g.leafCount_terminal S.true_label) S.ready S.rootReady
  have hd := g.decisionTreeMinimum_add_one_le_leafCount ho root hD
  have hready := S.ready
  rw [hls] at hL hready
  obtain ⟨ha0,hb0⟩ : a ≠ [] ∧ b ≠ [] := by
    cases hready with
    | cons ha _ hs =>
      cases hs with
      | cons hb _ _ => exact ⟨ha,hb⟩
  have ha1 : 1 ≤ a.length := by cases a <;> simp_all
  have hb1 : 1 ≤ b.length := by cases b <;> simp_all
  simp only [layerBudget,Nat.add_zero] at hB ⊢
  have hbq : 0 < 1+((a.length+b.length:ℕ):ℚ) := by positivity
  rw [div_lt_div_iff₀ hbq (by norm_num)]
  by_cases ha : a.length = 1 <;> by_cases hb : b.length = 1
  · simp [sweep,step,ha,hb] at hL ⊢
    have H : D ≤ 4 := by omega
    have Hq : (D:ℚ) ≤ 4 := by exact_mod_cast H
    linarith
  · simp [sweep,step,ha,hb] at hL
    have H : D ≤ 5 := by omega
    have E : a.length + b.length = 3 := by omega
    have Hq : (D:ℚ) ≤ 5 := by exact_mod_cast H
    norm_num [E]
    linarith
  · simp [sweep,step,ha,hb] at hL
    have H : D ≤ 5 := by omega
    have E : a.length + b.length = 3 := by omega
    have Hq : (D:ℚ) ≤ 5 := by exact_mod_cast H
    norm_num [E]
    linarith
  · omega

theorem small_budget_three [Fintype V] {g : RankedBDD 3 V} {root : V}
    (ho : g.Ordered) {t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1)
    (he : ∀ i, g.Essential root i) (hB : (g.branchFinset root).card ≤ 4)
    {D : ℕ} (hD : DecisionTree.IsMinSize (fun x => g.eval x root) D) :
    (D:ℚ)/((g.branchFinset root).card:ℚ) < 7/5 := by
  let S := g.certifiedSweepOfEssential ho hred (by decide) he
  have hlen : S.layers.length = 2 := by
    change (g.descendingLayers root 1 2).length = 2
    simp
  have hbud : 1+layerBudget S.layers = (g.branchFinset root).card := by
    change 1+layerBudget (g.descendingLayers root 1 2) = _
    rw [descendingLayers_budget, g.branchFinset_card ho (by decide) he]
  have hbudQ : 1+(layerBudget S.layers:ℚ) = ((g.branchFinset root).card:ℚ) := by
    exact_mod_cast hbud
  obtain ⟨a,b,hls⟩ : ∃ a b, S.layers = [a,b] := by
    generalize h : S.layers = L at hlen
    cases L with
    | nil => simp at hlen
    | cons a L =>
      cases L with
      | nil => simp at hlen
      | cons b L =>
        cases L with
        | nil => exact ⟨a,b,rfl⟩
        | cons c L => simp at hlen
  have hs := two_layers_small_budget ho S a b hls (by rw [← hls,hbud]; exact hB) hD
  rwa [← hls,hbudQ] at hs


theorem ratio_bound_and_equality_all_essential [Fintype V] (g : RankedBDD n V)
    (ho : g.Ordered) {root t0 t1 : V}
    (hred : g.ReducedForSweep (root := root) t0 t1) (hn : 3 ≤ n)
    (he : ∀ i, g.Essential root i)
    {D : ℕ} (hD : DecisionTree.IsMinSize (fun x => g.eval x root) D) :
    let B := (g.branchFinset root).card
    (D:ℚ)/(B:ℚ) ≤ ((2:ℚ)^n-1)/(2*(n:ℚ)-1) ∧
    ((D:ℚ)/(B:ℚ) = ((2:ℚ)^n-1)/(2*(n:ℚ)-1) ↔
      B = 2*n-1 ∧
        ((fun x => g.eval x root) = DecisionTree.oddParity ∨
        (fun x => g.eval x root) = (fun x => !DecisionTree.oddParity x))) := by
  dsimp only
  by_cases hb : (g.branchFinset root).card ≤ 2*n-2
  · have hs : (D:ℚ)/((g.branchFinset root).card:ℚ) < ((2:ℚ)^n-1)/(2*(n:ℚ)-1) := by
      by_cases hthree : n = 3
      · subst n
        have hh : (g.branchFinset root).card ≤ 4 := by omega
        convert small_budget_three ho hred he hh hD using 1
        norm_num
      · exact g.small_budget_strict_reachable ho hred (by omega) he hb hD
    exact ⟨hs.le,⟨fun e => (hs.ne e).elim,fun ⟨e,_⟩ => by omega⟩⟩
  · exact ⟨DecisionTree.large_budget_ratio_bound hD (by omega) (by omega),
      DecisionTree.large_budget_equality_iff hD (by omega) (by omega)⟩

#print axioms branches_ge_of_parity
#print axioms ParityWitness.ordered
#print axioms ParityWitness.label_injective
#print axioms ParityWitness.reduced
#print axioms ParityWitness.root_parity
#print axioms ParityWitness.root_complement
#print axioms ParityWitness.exact_size
#print axioms small_budget_three
#print axioms ratio_bound_and_equality_all_essential

end O1Unfolding.RankedBDD

