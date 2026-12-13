import O1CoordinateTreeTransport

namespace O1Unfolding.RankedBDD

open DecisionTree
open O1PathCounts

variable {m n : ℕ} {V : Type*}

noncomputable def compressionLabel (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    (v : V) : Label m V :=
  match g.label v with
  | .terminal b => .terminal b
  | .branch i l r =>
    match back e i with
    | some j => .branch j l r
    | none => .terminal false

theorem compressionLabel_branch_iff (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    (v : V) (j : Fin m) (l r : V) :
    g.compressionLabel e v = .branch j l r ↔ g.label v = .branch (e j) l r := by
  constructor
  · intro h
    cases hl : g.label v with
    | terminal b => simp [compressionLabel,hl] at h
    | branch i a b =>
      cases hb : back e i with
      | none => simp [compressionLabel,hl,hb] at h
      | some k =>
        simp only [compressionLabel,hl,hb,Label.branch.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        rw [back_sound e hb]
  · intro h
    simp [compressionLabel,h,back_relabel]

noncomputable def compress (g : RankedBDD n V) (e : Fin m ↪ Fin n) : RankedBDD m V where
  label := g.compressionLabel e
  rank := g.rank
  childRank := by
    intro v j l r h
    exact g.childRank v (e j) l r ((g.compressionLabel_branch_iff e v j l r).1 h)

theorem compress_branch_iff (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    (v : V) (j : Fin m) (l r : V) :
    (g.compress e).label v = .branch j l r ↔ g.label v = .branch (e j) l r :=
  g.compressionLabel_branch_iff e v j l r

theorem compress_terminal_of_terminal (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {v : V} {b : Bool} (h : g.label v = .terminal b) :
    (g.compress e).label v = .terminal b := by
  simp [compress,compressionLabel,h]

def CoversQueries (g : RankedBDD n V) (root : V) (e : Fin m ↪ Fin n) : Prop :=
  ∀ v, g.Reachable root v → ∀ i l r, g.label v = .branch i l r → ∃ j, e j = i

theorem compress_terminal_iff_of_reachable (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {root v : V} (hc : g.CoversQueries root e) (hv : g.Reachable root v) (b : Bool) :
    (g.compress e).label v = .terminal b ↔ g.label v = .terminal b := by
  constructor
  · intro h
    cases hl : g.label v with
    | terminal c =>
      have h' := (g.compress_terminal_of_terminal e hl).symm.trans h
      injection h' with h'
      rw [h']
    | branch i l r =>
      obtain ⟨j,hj⟩ := hc v hv i l r hl
      have h' := (g.compress_branch_iff e v j l r).2 (by simpa [hj] using hl)
      rw [h] at h'
      cases h'
  · exact g.compress_terminal_of_terminal e

theorem compress_reach_iff (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {root : V} (hc : g.CoversQueries root e) (v : V) :
    (g.compress e).Reachable root v ↔ g.Reachable root v := by
  constructor
  · intro h
    induction h with
    | root => exact .root
    | @low u j a b hu hl ih => exact .low ih ((g.compress_branch_iff e u j a b).1 hl)
    | @high u j a b hu hl ih => exact .high ih ((g.compress_branch_iff e u j a b).1 hl)
  · intro h
    induction h with
    | root => exact .root
    | @low u i a b hu hl ih =>
      obtain ⟨j,rfl⟩ := hc u hu i a b hl
      exact .low ih ((g.compress_branch_iff e u j a b).2 hl)
    | @high u i a b hu hl ih =>
      obtain ⟨j,rfl⟩ := hc u hu i a b hl
      exact .high ih ((g.compress_branch_iff e u j a b).2 hl)

theorem compress_ordered (g : RankedBDD n V) (e : Fin m ↪o Fin n) (ho : g.Ordered) :
    (g.compress e.toEmbedding).Ordered := by
  intro v i l r h u hu j a b hh
  have hi := (g.compress_branch_iff e.toEmbedding v i l r).1 h
  have hj := (g.compress_branch_iff e.toEmbedding u j a b).1 hh
  exact e.strictMono.lt_iff_lt.1 (ho v (e i) l r hi u hu (e j) a b hj)

theorem compress_eval_of_reachable (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {root : V} (hc : g.CoversQueries root e) (v : V) (hv : g.Reachable root v)
    (d : Fin n → Bool) (x : Fin m → Bool) :
    (g.compress e).eval x v = g.eval (extend e d x) v := by
  cases hl : g.label v with
  | terminal b =>
    have h := g.compress_terminal_of_terminal e hl
    rw [eval,eval,hl,h]
  | branch i l r =>
    obtain ⟨j,rfl⟩ := hc v hv i l r hl
    have h := (g.compress_branch_iff e v j l r).2 hl
    have hlt := g.childRank v _ _ _ hl
    rw [eval,eval,hl,h]
    change (if x j then (g.compress e).eval x r else (g.compress e).eval x l) =
      (if extend e d x (e j) then g.eval (extend e d x) r else g.eval (extend e d x) l)
    have he : extend e d x (e j) = x j := by simp [extend,back_relabel]
    rw [he]
    split
    · exact g.compress_eval_of_reachable e hc r (.high hv hl) d x
    · exact g.compress_eval_of_reachable e hc l (.low hv hl) d x
termination_by g.rank v
decreasing_by all_goals first | exact hlt.1 | exact hlt.2

theorem compress_factors (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {root : V} (hc : g.CoversQueries root e) (x : Fin n → Bool) :
    g.eval x root = (g.compress e).eval (fun j => x (e j)) root := by
  let d : Fin n → Bool := fun _ => false
  exact (g.eval_factors_through_queries root e d x hc).trans
    (g.compress_eval_of_reachable e hc root .root d _).symm

theorem compress_count [Fintype V] (g : RankedBDD n V) (e : Fin m ↪ Fin n)
    {root : V} (hc : g.CoversQueries root e) :
    (g.compress e).branchFinset root = g.branchFinset root := by
  classical
  ext v
  simp only [branchFinset,Finset.mem_filter,Finset.mem_univ,true_and,ReachableBranch,
    g.compress_reach_iff e hc]
  constructor
  · rintro ⟨hv,j,l,r,h⟩
    exact ⟨hv,e j,l,r,(g.compress_branch_iff e v j l r).1 h⟩
  · rintro ⟨hv,i,l,r,h⟩
    obtain ⟨j,rfl⟩ := hc v hv i l r h
    exact ⟨hv,j,l,r,(g.compress_branch_iff e v j l r).2 h⟩


structure FullyReduced (g : RankedBDD n V) (root t0 t1 : V) : Prop
    extends g.ReducedForSweep (root := root) t0 t1 where
  label_unique :
    ∀ u v, g.Reachable root u → g.Reachable root v → g.label u = g.label v → u = v

theorem compress_fullyReduced (g : RankedBDD n V) (e : Fin m ↪ Fin n) {root t0 t1 : V}
    (hc : g.CoversQueries root e) (hr : g.FullyReduced root t0 t1) :
    (g.compress e).FullyReduced root t0 t1 := by
  refine ⟨⟨g.compress_terminal_of_terminal e hr.false_label,
    g.compress_terminal_of_terminal e hr.true_label,?_,?_⟩,?_⟩
  · intro v hv b h
    have hv' := (g.compress_reach_iff e hc v).1 hv
    exact hr.canonical v hv' b ((g.compress_terminal_iff_of_reachable e hc hv' b).1 h)
  · intro v hv j l r h
    exact hr.distinct v ((g.compress_reach_iff e hc v).1 hv) (e j) l r
      ((g.compress_branch_iff e v j l r).1 h)
  · intro u v hu hv h
    have hu' := (g.compress_reach_iff e hc u).1 hu
    have hv' := (g.compress_reach_iff e hc v).1 hv
    apply hr.label_unique u v hu' hv'
    cases hl : (g.compress e).label u with
    | terminal b =>
      exact ((g.compress_terminal_iff_of_reachable e hc hu' b).1 hl).trans
        ((g.compress_terminal_iff_of_reachable e hc hv' b).1 (h.symm.trans hl)).symm
    | branch j l r =>
      exact ((g.compress_branch_iff e u j l r).1 hl).trans
        ((g.compress_branch_iff e v j l r).1 (h.symm.trans hl)).symm

noncomputable def querySet (g : RankedBDD n V) (root : V) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ v, g.Reachable root v ∧ ∃ l r, g.label v = .branch i l r

theorem mem_querySet (g : RankedBDD n V) (root : V) (i : Fin n) :
    i ∈ g.querySet root ↔ ∃ v, g.Reachable root v ∧ ∃ l r, g.label v = .branch i l r := by
  classical
  simp [querySet]

theorem mem_querySet_iff_essential (g : RankedBDD n V) (ho : g.Ordered) {root t0 t1 : V}
    (h : g.FullyReduced root t0 t1) (i : Fin n) :
    i ∈ g.querySet root ↔ g.Essential root i :=
  (g.mem_querySet root i).trans (g.essential_iff_reachable_query ho h.label_unique h.distinct i).symm

noncomputable def essentialOrder (g : RankedBDD n V) (root : V) :
    Fin (g.querySet root).card ↪o Fin n := (g.querySet root).orderEmbOfFin rfl

theorem essentialOrder_mem (g : RankedBDD n V) (root : V) (j : Fin (g.querySet root).card) :
    g.essentialOrder root j ∈ g.querySet root := by
  exact ((g.querySet root).orderIsoOfFin rfl j).property

theorem essentialOrder_surj (g : RankedBDD n V) (root : V) {i : Fin n}
    (hi : i ∈ g.querySet root) : ∃ j, g.essentialOrder root j = i := by
  let o := (g.querySet root).orderIsoOfFin rfl
  exact ⟨o.symm ⟨i,hi⟩,congrArg Subtype.val (o.apply_symm_apply ⟨i,hi⟩)⟩

theorem essentialOrder_covers (g : RankedBDD n V) (root : V) :
    g.CoversQueries root (g.essentialOrder root).toEmbedding := by
  intro v hv i l r h
  exact g.essentialOrder_surj root ((g.mem_querySet root i).2 ⟨v,hv,l,r,h⟩)

noncomputable def essentialDiagram (g : RankedBDD n V) (root : V) :
    RankedBDD (g.querySet root).card V := g.compress (g.essentialOrder root).toEmbedding

theorem essentialDiagram_ordered (g : RankedBDD n V) (ho : g.Ordered) (root : V) :
    (g.essentialDiagram root).Ordered := g.compress_ordered _ ho

theorem essentialDiagram_fullyReduced (g : RankedBDD n V) {root t0 t1 : V}
    (h : g.FullyReduced root t0 t1) : (g.essentialDiagram root).FullyReduced root t0 t1 :=
  g.compress_fullyReduced _ (g.essentialOrder_covers root) h

theorem essentialDiagram_count [Fintype V] (g : RankedBDD n V) (root : V) :
    (g.essentialDiagram root).branchFinset root = g.branchFinset root :=
  g.compress_count _ (g.essentialOrder_covers root)

theorem essentialDiagram_eval (g : RankedBDD n V) (root : V) (x : Fin n → Bool) :
    g.eval x root = (g.essentialDiagram root).eval (fun j => x (g.essentialOrder root j)) root :=
  g.compress_factors _ (g.essentialOrder_covers root) x

theorem essentialDiagram_all_essential (g : RankedBDD n V) (ho : g.Ordered) {root t0 t1 : V}
    (hr : g.FullyReduced root t0 t1) (j : Fin (g.querySet root).card) :
    (g.essentialDiagram root).Essential root j := by
  let e := g.essentialOrder root
  let gc := g.essentialDiagram root
  have hred := g.essentialDiagram_fullyReduced hr
  obtain ⟨v,hv,l,r,hl⟩ := (g.mem_querySet root (e j)).1 (g.essentialOrder_mem root j)
  apply (gc.essential_iff_reachable_query (g.essentialDiagram_ordered ho root)
    hred.label_unique hred.distinct j).2
  exact ⟨v,(g.compress_reach_iff e.toEmbedding (g.essentialOrder_covers root) v).2 hv,
    l,r,(g.compress_branch_iff e.toEmbedding v j l r).2 hl⟩

theorem essentialDiagram_minSize_preserved (g : RankedBDD n V) (root : V)
    {D D' : ℕ} (hD : IsMinSize (fun x => g.eval x root) D)
    (hD' : IsMinSize (fun x => (g.essentialDiagram root).eval x root) D') :
    D = D' := minSize_preserved (g.essentialOrder root).toEmbedding
      (g.essentialDiagram_eval root) hD hD'

#print axioms essentialDiagram_count
#print axioms essentialDiagram_eval
#print axioms essentialDiagram_all_essential
#print axioms essentialDiagram_minSize_preserved


theorem minSize_le_branchCount_small [Fintype V] (g : RankedBDD n V)
    (ho : g.Ordered) {root t0 t1 : V} (hr : g.FullyReduced root t0 t1)
    (he : ∀ i, g.Essential root i) (hn : n ≤ 2)
    {D : ℕ} (hD : IsMinSize (fun x => g.eval x root) D) :
    D ≤ (g.branchFinset root).card := by
  have hpow := min_add_one_le_pow hD
  by_cases hzero : n = 0
  · subst n; simp at hpow; omega
  have hp : 0 < n := by omega
  have hcard := g.branchFinset_card ho hp he
  by_cases hone : n = 1
  · subst n; norm_num at hpow; omega
  have htwo : n = 2 := by omega
  subst n
  norm_num at hpow
  by_cases hlarge : 3 ≤ (g.branchFinset root).card
  · omega
  let S := g.certifiedSweepOfEssential ho hr.toReducedForSweep (by decide) he
  have hlen : S.layers.length = 1 := by
    change (g.descendingLayers root 1 1).length = 1
    simp
  have hbd : 1+layerBudget S.layers = (g.branchFinset root).card := by
    change 1+layerBudget (g.descendingLayers root 1 1) = _
    rw [g.descendingLayers_budget, hcard]
  obtain ⟨a,hla⟩ : ∃ a, S.layers = [a] := by
    generalize h : S.layers = L at hlen
    cases L with
    | nil => simp at hlen
    | cons a L =>
      cases L with
      | nil => exact ⟨a,rfl⟩
      | cons b L => simp at hlen
  have hready := S.ready
  rw [hla] at hready hbd
  have hapos : 0 < a.length := by
    cases hready with
    | cons hh _ _ => cases a <;> simp_all
  simp only [layerBudget,Nat.add_zero] at hbd
  have ha : a.length = 1 := by omega
  have hL := O1PathCounts.rootCount_le_sweep
    (g.leafCount_terminal S.false_label) (g.leafCount_terminal S.true_label)
    S.ready S.rootReady
  rw [hla] at hL
  simp [sweep,step,ha] at hL
  have hd := g.decisionTreeMinimum_add_one_le_leafCount ho root hD
  omega

def ratioThreshold (n : ℕ) : ℚ := ((2:ℚ)^n-1)/(2*(n:ℚ)-1)

theorem ratioThreshold_step (k : ℕ) (hk : 2 ≤ k) :
    ratioThreshold k < ratioThreshold (k+1) := by
  have hkQ : (2:ℚ) ≤ k := by exact_mod_cast hk
  unfold ratioThreshold
  push_cast
  rw [pow_succ,div_lt_div_iff₀ (by linarith) (by linarith)]
  have hmul : 0 < (2*(k:ℚ)-3)*(2:ℚ)^k := mul_pos (by linarith) (by positivity)
  nlinarith

theorem ratioThreshold_strict {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    ratioThreshold a < ratioThreshold b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a = b
    · subst a
      exact ratioThreshold_step b ha
    · exact (ih (by omega)).trans (ratioThreshold_step b (by omega))

theorem one_lt_ratioThreshold {n : ℕ} (hn : 3 ≤ n) : 1 < ratioThreshold n := by
  have h := ratioThreshold_strict (a := 2) (b := n) (by decide) (by omega)
  norm_num [ratioThreshold] at h
  exact h

theorem ratio_small_le_one {D B : ℕ} (h : D ≤ B) :
    (D:ℚ)/(B:ℚ) ≤ 1 := by
  by_cases hz : B = 0
  · simp [hz]
  · have hb : (0:ℚ) < B := by
      exact_mod_cast (show 0 < B by omega)
    rw [div_le_iff₀ hb,one_mul]
    exact_mod_cast h


theorem parity_all_essential (g : RankedBDD n V) {root : V}
    (hf : (fun x => g.eval x root) = oddParity ∨
      (fun x => g.eval x root) = (fun x => !oddParity x)) :
    ∀ i, g.Essential root i := by
  intro i
  let x : Fin n → Bool := fun _ => false
  refine ⟨x,DecisionTree.flip x i,fun j hj => by simp [DecisionTree.flip,hj],?_⟩
  exact (all_flips_iff_parity_or_complement (fun x => g.eval x root)).2 hf x i

theorem ratio_bound_and_equality_fixed_order [Fintype V] (g : RankedBDD n V)
    (ho : g.Ordered) {root t0 t1 : V}
    (hr : g.FullyReduced root t0 t1) (hn : 3 ≤ n)
    {D : ℕ} (hD : IsMinSize (fun x => g.eval x root) D) :
    let B := (g.branchFinset root).card
    (D:ℚ)/(B:ℚ) ≤ ratioThreshold n ∧
    ((D:ℚ)/(B:ℚ) = ratioThreshold n ↔ B = 2*n-1 ∧
      ((fun x => g.eval x root) = oddParity ∨
      (fun x => g.eval x root) = (fun x => !oddParity x))) := by
  classical
  dsimp only
  by_cases hE : ∀ i, g.Essential root i
  · exact g.ratio_bound_and_equality_all_essential ho hr.toReducedForSweep hn hE hD
  have hsub : g.querySet root ⊂ (Finset.univ : Finset (Fin n)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    intro hh
    apply hE
    intro i
    exact (g.mem_querySet_iff_essential ho hr i).1 (by simp [hh])
  have hs : (g.querySet root).card < n := by
    simpa using Finset.card_lt_card hsub
  let G := g.essentialDiagram root
  have hO := g.essentialDiagram_ordered ho root
  have hR := g.essentialDiagram_fullyReduced hr
  have hE' := g.essentialDiagram_all_essential ho hr
  obtain ⟨D',hD'⟩ := G.exists_decisionTreeMinimum hO root
  have hd := g.essentialDiagram_minSize_preserved root hD hD'
  have hB := g.essentialDiagram_count root
  have hlt : (D:ℚ)/((g.branchFinset root).card:ℚ) < ratioThreshold n := by
    by_cases hm : (g.querySet root).card ≤ 2
    · have hle := G.minSize_le_branchCount_small hO hR hE' hm hD'
      change D' ≤ ((g.essentialDiagram root).branchFinset root).card at hle
      rw [hB,← hd] at hle
      exact (ratio_small_le_one hle).trans_lt (one_lt_ratioThreshold hn)
    · have hle := (G.ratio_bound_and_equality_all_essential hO hR.toReducedForSweep
        (by omega) hE' hD').1
      change (D':ℚ)/(((g.essentialDiagram root).branchFinset root).card:ℚ) ≤
        ratioThreshold (g.querySet root).card at hle
      rw [hB,← hd] at hle
      exact hle.trans_lt (ratioThreshold_strict (by omega) hs)
  refine ⟨hlt.le,⟨fun hh => (hlt.ne hh).elim,?_⟩⟩
  exact fun ⟨_,hp⟩ => (hE (g.parity_all_essential hp)).elim

#print axioms ratio_bound_and_equality_fixed_order


def OrderedBy (g : RankedBDD n V) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ v i l r, g.label v = .branch i l r →
    ∀ u, u = l ∨ u = r → ∀ j a b, g.label u = .branch j a b →
      p.symm i < p.symm j

theorem orderedBy_id (g : RankedBDD n V) (ho : g.Ordered) :
    g.OrderedBy (Equiv.refl _) := ho

theorem perm_covers (g : RankedBDD n V) (p : Equiv.Perm (Fin n)) (root : V) :
    g.CoversQueries root p.toEmbedding :=
  fun _ _ i _ _ _ => ⟨p.symm i,p.apply_symm_apply i⟩

theorem compress_ordered_of_orderedBy (g : RankedBDD n V) (p : Equiv.Perm (Fin n))
    (ho : g.OrderedBy p) : (g.compress p.toEmbedding).Ordered := by
  intro v i l r hv u hu j a b hj
  have h := ho v (p i) l r ((g.compress_branch_iff p.toEmbedding v i l r).1 hv)
    u hu (p j) a b ((g.compress_branch_iff p.toEmbedding u j a b).1 hj)
  simpa using h

theorem ratio_bound_and_equality_orderedBy [Fintype V] (g : RankedBDD n V)
    (p : Equiv.Perm (Fin n)) (ho : g.OrderedBy p) {root t0 t1 : V}
    (hr : g.FullyReduced root t0 t1) (hn : 3 ≤ n)
    {D : ℕ} (hD : IsMinSize (fun x => g.eval x root) D) :
    let B := (g.branchFinset root).card
    (D:ℚ)/(B:ℚ) ≤ ratioThreshold n ∧
    ((D:ℚ)/(B:ℚ) = ratioThreshold n ↔ B = 2*n-1 ∧
      ((fun x => g.eval x root) = oddParity ∨
      (fun x => g.eval x root) = (fun x => !oddParity x))) := by
  let G := g.compress p.toEmbedding
  have hp := g.perm_covers p root
  have ho' : G.Ordered := g.compress_ordered_of_orderedBy p ho
  have hr' : G.FullyReduced root t0 t1 := g.compress_fullyReduced p.toEmbedding hp hr
  obtain ⟨D',hD'⟩ := G.exists_decisionTreeMinimum ho' root
  have hd := minSize_preserved p.toEmbedding (g.compress_factors p.toEmbedding hp) hD hD'
  have hB := g.compress_count p.toEmbedding hp
  obtain ⟨hle,heq⟩ := G.ratio_bound_and_equality_fixed_order ho' hr' hn hD'
  change (g.compress p.toEmbedding).branchFinset root = g.branchFinset root at hB
  change (D':ℚ)/(((g.compress p.toEmbedding).branchFinset root).card:ℚ) ≤ ratioThreshold n at hle
  change ((D':ℚ)/(((g.compress p.toEmbedding).branchFinset root).card:ℚ) = ratioThreshold n ↔
    ((g.compress p.toEmbedding).branchFinset root).card = 2*n-1 ∧
     ((fun x => G.eval x root) = oddParity ∨
      (fun x => G.eval x root) = (fun x => !oddParity x))) at heq
  rw [← hd,hB] at hle heq
  have hiff :
      ((fun x => G.eval x root) = oddParity ∨
        (fun x => G.eval x root) = (fun x => !oddParity x)) ↔
      ((fun x => g.eval x root) = oddParity ∨
        (fun x => g.eval x root) = (fun x => !oddParity x)) := by
    rw [← full_min_iff_parity_or_complement hD,← full_min_iff_parity_or_complement hD',hd]
  rw [hiff] at heq
  exact ⟨hle,heq⟩

end O1Unfolding.RankedBDD

namespace O1Unfolding

open RankedBDD DecisionTree

structure OrderedPresentation {n : ℕ} (f : (Fin n → Bool) → Bool) where
  K : Type
  fin : Fintype K
  g : RankedBDD n K
  root : K
  zero : K
  one : K
  order : Equiv.Perm (Fin n)
  ordered : g.OrderedBy order
  reduced : g.FullyReduced root zero one
  correct : ∀ x, g.eval x root = f x

namespace OrderedPresentation

noncomputable def size {f : (Fin n → Bool) → Bool} (P : OrderedPresentation f) : ℕ :=
  (@RankedBDD.branchFinset n P.K P.g P.fin P.root).card

def IsMinimum {f : (Fin n → Bool) → Bool} (B : ℕ) : Prop :=
  (∃ P : OrderedPresentation f, P.size = B) ∧
  ∀ P : OrderedPresentation f, B ≤ P.size

theorem exists_minimum {f : (Fin n → Bool) → Bool} (h : Nonempty (OrderedPresentation f)) :
    ∃ B, IsMinimum (f := f) B := by
  classical
  obtain ⟨P⟩ := h
  have hg : ∃ B, ∃ P : OrderedPresentation f, P.size = B := ⟨P.size,P,rfl⟩
  exact ⟨Nat.find hg,Nat.find_spec hg,fun Q => Nat.find_min' hg ⟨Q,rfl⟩⟩

theorem ratio_bound_of_minimum {D B : ℕ} {f : (Fin n → Bool) → Bool}
    (hn : 3 ≤ n) (hD : DecisionTree.IsMinSize f D) (hB : IsMinimum (f := f) B) :
    (D:ℚ)/(B:ℚ) ≤ ratioThreshold n := by
  obtain ⟨P,hP⟩ := hB.1
  letI := P.fin
  have hF : (fun x => P.g.eval x P.root) = f := funext P.correct
  have ht : DecisionTree.IsMinSize (fun x => P.g.eval x P.root) D := by rwa [hF]
  have hh := (P.g.ratio_bound_and_equality_orderedBy P.order P.ordered P.reduced hn ht).1
  change (D:ℚ)/(P.size:ℚ) ≤ ratioThreshold n at hh
  simpa [hP] using hh

noncomputable def parityPresentation (hn : 0 < n) :
    OrderedPresentation (@oddParity n) where
  K := ParityWitness.Key n
  fin := inferInstance
  g := ParityWitness.diagram n
  root := ParityWitness.root hn false
  zero := .inl false
  one := .inl true
  order := Equiv.refl _
  ordered := (ParityWitness.diagram n).orderedBy_id (ParityWitness.ordered n)
  reduced :=
    ⟨ParityWitness.reduced hn false,fun _ _ _ _ h => ParityWitness.label_injective h⟩
  correct := congrFun (ParityWitness.root_parity hn)

noncomputable def complementPresentation (hn : 0 < n) :
    OrderedPresentation (fun x : Fin n → Bool => !oddParity x) where
  K := ParityWitness.Key n
  fin := inferInstance
  g := ParityWitness.diagram n
  root := ParityWitness.root hn true
  zero := .inl false
  one := .inl true
  order := Equiv.refl _
  ordered := (ParityWitness.diagram n).orderedBy_id (ParityWitness.ordered n)
  reduced :=
    ⟨ParityWitness.reduced hn true,fun _ _ _ _ h => ParityWitness.label_injective h⟩
  correct := congrFun (ParityWitness.root_complement hn)

theorem parity_complement_minimum {f : (Fin n → Bool) → Bool} (hn : 3 ≤ n)
    (hf : f = oddParity ∨ f = (fun x => !oddParity x)) :
    IsMinimum (f := f) (2*n-1) := by
  have hW : ∃ P : OrderedPresentation f, P.size = 2*n-1 := by
    rcases hf with rfl | rfl
    · exact ⟨parityPresentation (by omega), ParityWitness.exact_size (by omega) false⟩
    · exact ⟨complementPresentation (by omega), ParityWitness.exact_size (by omega) true⟩
  refine ⟨hW,?_⟩
  intro P
  letI := P.fin
  let G := P.g.compress P.order.toEmbedding
  have hc := P.g.perm_covers P.order P.root
  have ho := P.g.compress_ordered_of_orderedBy P.order P.ordered
  have he := P.g.compress_factors P.order.toEmbedding hc
  have hF : (fun x => P.g.eval x P.root) = f := funext P.correct
  obtain ⟨D,hD⟩ := DecisionTree.exists_isMinSize (f := f) (by
    obtain ⟨t,ht,_⟩ := DecisionTree.exists_represents_le_pow f
    exact ⟨t,ht⟩)
  have hDg : DecisionTree.IsMinSize (fun x => P.g.eval x P.root) D := by rwa [hF]
  obtain ⟨D',hD'⟩ := G.exists_decisionTreeMinimum ho P.root
  have hd := minSize_preserved P.order.toEmbedding he hDg hD'
  have hFull : D+1 = 2^n := (full_min_iff_parity_or_complement hD).2 hf
  rw [hd] at hFull
  have hf' := (full_min_iff_parity_or_complement hD').1 hFull
  have hlow := G.branches_ge_of_parity ho hf' (by omega)
  change 2*n-1 ≤ ((P.g.compress P.order.toEmbedding).branchFinset P.root).card at hlow
  rw [P.g.compress_count P.order.toEmbedding hc] at hlow
  exact hlow


theorem minimum_ratio_equality_iff {D B : ℕ} {f : (Fin n → Bool) → Bool}
    (hn : 3 ≤ n) (hD : DecisionTree.IsMinSize f D) (hB : IsMinimum (f := f) B) :
    (D:ℚ)/(B:ℚ) = ratioThreshold n ↔
      f = oddParity ∨ f = (fun x => !oddParity x) := by
  obtain ⟨P,hP⟩ := hB.1
  letI := P.fin
  have hF : (fun x => P.g.eval x P.root) = f := funext P.correct
  have hDg : DecisionTree.IsMinSize (fun x => P.g.eval x P.root) D := by rwa [hF]
  have hh := (P.g.ratio_bound_and_equality_orderedBy P.order P.ordered P.reduced hn hDg).2
  change ((D:ℚ)/(P.size:ℚ) = ratioThreshold n ↔ P.size = 2*n-1 ∧
    ((fun x => P.g.eval x P.root) = oddParity ∨
       (fun x => P.g.eval x P.root) = (fun x => !oddParity x))) at hh
  rw [hP,hF] at hh
  constructor
  · exact fun he => (hh.1 he).2
  · intro he
    have hMin := parity_complement_minimum hn he
    obtain ⟨Q,hQ⟩ := hMin.1
    have hle := hB.2 Q
    have hge := hMin.2 P
    apply hh.2
    exact ⟨by omega,he⟩

#print axioms RankedBDD.ratio_bound_and_equality_orderedBy
#print axioms exists_minimum
#print axioms parity_complement_minimum
#print axioms minimum_ratio_equality_iff

end OrderedPresentation
end O1Unfolding

