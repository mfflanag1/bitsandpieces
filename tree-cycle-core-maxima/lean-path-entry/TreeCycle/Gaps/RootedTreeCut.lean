import TreeCycle.Gaps.L47_gm_mem_core_iff

open scoped BigOperators

namespace TriMarket.Gaps.TreeCut

open Finset
noncomputable section

set_option linter.unusedSectionVars false

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def children (root : V) (parent : V → V) (v : V) : Finset V :=
  univ.filter fun b => b ≠ root ∧ parent b = v

def nonroot (root : V) : Finset V := univ.filter fun b => b ≠ root

structure RootedChart (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  subtree : V → Finset V
  root_univ : subtree root = univ
  self_mem : ∀ v, v ∈ subtree v
  sum_partition : ∀ (f : V → ℝ) v, (∑ w ∈ subtree v, f w) =
    f v + ∑ b ∈ children root parent v, ∑ w ∈ subtree b, f w
  parent_outside : ∀ b, b ≠ root → parent b ∉ subtree b
  same_side_other : ∀ b v, b ≠ root → v ≠ root → v ≠ b →
    (parent v ∈ subtree b ↔ v ∈ subtree b)


/-- A chart can be supplied as a finite disjoint partition of each subtree. -/
def chart_of_partition (root : V) (parent : V → V) (S : V → Finset V)
    (hroot : S root = univ)
    (hpart : ∀ v, S v = insert v ((children root parent v).biUnion S))
    (hself : ∀ v, v ∉ (children root parent v).biUnion S)
    (hdisj : ∀ v, (↑(children root parent v) : Set V).PairwiseDisjoint S)
    (hout : ∀ b, b ≠ root → parent b ∉ S b)
    (hside : ∀ b v, b ≠ root → v ≠ root → v ≠ b → (parent v ∈ S b ↔ v ∈ S b)) :
    RootedChart V := by
  refine ⟨root,parent,S,hroot,?_,?_,hout,hside⟩
  · intro v
    rw [hpart v]
    exact Finset.mem_insert_self _ _
  · intro f v
    rw [hpart v,Finset.sum_insert (hself v),Finset.sum_biUnion (hdisj v)]

variable (C : RootedChart V)

def childSet (v : V) : Finset V := children C.root C.parent v

def s (v : V) : ℝ := (C.subtree v).card

theorem s_eq (v : V) : s C v = 1 + ∑ b ∈ childSet C v, s C b := by
  simpa [s,childSet] using C.sum_partition (fun _ => (1:ℝ)) v

theorem s_root : s C C.root = (Fintype.card V : ℝ) := by
  simp [s,C.root_univ]

theorem sum_childSet (f : V → V → ℝ) :
    (∑ v, ∑ b ∈ childSet C v, f v b) = ∑ b ∈ nonroot C.root, f (C.parent b) b := by
  unfold childSet children nonroot
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b = C.root
  · simp [h]
  · simp [h]

variable (A : V → J → J → ℝ)

def diag (b : V) (j : J) : ℝ := A b j j

def reconstruct (g : V → J → ℝ) (i : V × J) : ℝ :=
  g i.1 i.2 - (∑ b ∈ childSet C i.1, g b i.2) +
    ∑ b ∈ childSet C i.1, diag A b i.2

def Constraints (g : V → J → ℝ) : Prop :=
  (∀ j, g C.root j = 0) ∧
  ∀ b, b ≠ C.root → ∀ i j, A b j i - diag A b j ≤ g b i - g b j

omit [Fintype J] [DecidableEq J] in
theorem reconstruct_pay (g : V → J → ℝ) (hg : ∀ j, g C.root j = 0) (t : V → J) :
    gpay (reconstruct C A g) t =
      ∑ b ∈ nonroot C.root, (g b (t b) - g b (t (C.parent b)) + diag A b (t (C.parent b))) := by
  unfold gpay reconstruct
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_childSet C, sum_childSet C]
  have eq := Finset.sum_erase_add (s := (univ : Finset V))
    (f := fun v => g v (t v)) (Finset.mem_univ C.root)
  rw [hg,add_zero] at eq
  have H : (univ.erase C.root : Finset V) = nonroot C.root := by
    ext v; simp [nonroot]
  rw [H] at eq
  exact congrArg (fun x : ℝ => x - (∑ b ∈ nonroot C.root, g b (t (C.parent b))) +
    ∑ b ∈ nonroot C.root, diag A b (t (C.parent b))) eq.symm

theorem reconstruct_diag (g : V → J → ℝ) (hg : ∀ j, g C.root j = 0) (j : J) :
    gpay (reconstruct C A g) (fun _ => j) = ∑ b ∈ nonroot C.root, diag A b j := by
  simp [reconstruct_pay C A g hg]

theorem reconstruct_total (g : V → J → ℝ) (hg : ∀ j, g C.root j = 0) :
    (∑ i, reconstruct C A g i) = ∑ j : J, ∑ b ∈ nonroot C.root, diag A b j := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => reconstruct_diag C A g hg j)

def MarketChart (M : GMarket V J) : Prop :=
  (∀ t, M.worth t = ∑ b ∈ nonroot C.root, A b (t (C.parent b)) (t b)) ∧
  M.v univ = ∑ j : J, ∑ b ∈ nonroot C.root, diag A b j

theorem reconstruct_mem_core {M : GMarket V J} (hM : MarketChart C A M)
    {g : V → J → ℝ} (hg : Constraints C A g) (hpos : ∀ i, 0 ≤ reconstruct C A g i) :
    reconstruct C A g ∈ M.core := by
  refine (gm_mem_core_iff M _).2 ⟨hpos,fun t => ?_,?_⟩
  · rw [hM.1, reconstruct_pay C A g hg.1]
    apply Finset.sum_le_sum
    intro b hb
    have hc := hg.2 b ((Finset.mem_filter.1 hb).2) (t b) (t (C.parent b))
    linarith
  · rw [reconstruct_total C A g hg.1,hM.2]


def clipped (g h : V → J → ℝ) (β : ℝ) (v : V) (j : J) : ℝ :=
  min (g v j) (h v j + s C v * β)

theorem clipped_constraints {g h : V → J → ℝ} (hg : Constraints C A g)
    (hh : Constraints C A h) {β : ℝ} (hb : 0 ≤ β) :
    Constraints C A (clipped C g h β) := by
  constructor
  · intro j
    unfold clipped
    rw [hg.1,hh.1,zero_add,min_eq_left]
    have hs : 0 ≤ s C C.root := by unfold s; positivity
    exact mul_nonneg hs hb
  · intro b hb' i j
    have hgi := hg.2 b hb' i j
    have hhi := hh.2 b hb' i j
    unfold clipped
    have hmin := min_le_min (show g b j + (A b j i - diag A b j) ≤ g b i by linarith)
      (show (h b j + s C b * β) + (A b j i - diag A b j) ≤ h b i + s C b * β by linarith)
    rw [min_add_add_right] at hmin
    linarith

theorem clipped_offroot {g h : V → J → ℝ} (β : ℝ) (v : V) (j : J) :
    min (reconstruct C A g (v,j)) (reconstruct C A h (v,j)+β) ≤
      reconstruct C A (clipped C g h β) (v,j) := by
  have h1 : (∑ b ∈ childSet C v, clipped C g h β b j) ≤ ∑ b ∈ childSet C v, g b j :=
    Finset.sum_le_sum (by intro b _; exact min_le_left _ _)
  have h2 : (∑ b ∈ childSet C v, clipped C g h β b j) ≤
      ∑ b ∈ childSet C v, (h b j + s C b*β) :=
    Finset.sum_le_sum (by intro b _; exact min_le_right _ _)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h2
  change min (g v j - (∑ b ∈ childSet C v, g b j) + ∑ b ∈ childSet C v, diag A b j)
    (h v j - (∑ b ∈ childSet C v, h b j) + (∑ b ∈ childSet C v, diag A b j) + β)
      ≤ clipped C g h β v j - (∑ b ∈ childSet C v, clipped C g h β b j) +
        ∑ b ∈ childSet C v, diag A b j
  unfold clipped at h1 h2 ⊢
  rw [s_eq C v,add_mul,one_mul]
  rcases min_cases (g v j) (h v j + (β + (∑ b ∈ childSet C v, s C b)*β)) with ⟨hm,_⟩ | ⟨hm,_⟩
  · rw [hm]
    exact (min_le_left _ _).trans (by linarith)
  · rw [hm]
    exact (min_le_right _ _).trans (by linarith)

theorem clipped_root {g h : V → J → ℝ} (hg : Constraints C A g) (hh : Constraints C A h)
    {β : ℝ} (hb : 0 ≤ β) (j : J) :
    max (reconstruct C A g (C.root,j))
      (reconstruct C A h (C.root,j)-((Fintype.card V : ℝ)-1)*β) ≤
      reconstruct C A (clipped C g h β) (C.root,j) := by
  have h1 : (∑ b ∈ childSet C C.root, clipped C g h β b j) ≤ ∑ b ∈ childSet C C.root, g b j :=
    Finset.sum_le_sum (by intro b _; exact min_le_left _ _)
  have h2 : (∑ b ∈ childSet C C.root, clipped C g h β b j) ≤
      ∑ b ∈ childSet C C.root, (h b j + s C b*β) :=
    Finset.sum_le_sum (by intro b _; exact min_le_right _ _)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h2
  have hsize : (∑ b ∈ childSet C C.root, s C b) = (Fintype.card V : ℝ)-1 := by
    have hs := s_eq C C.root
    rw [s_root] at hs
    linarith
  rw [hsize] at h2
  have h0 := (clipped_constraints C A hg hh hb).1 j
  unfold reconstruct
  simp only [hg.1,hh.1,h0]
  exact max_le (by linarith) (by linarith)

theorem clipping_core {M : GMarket V J} (hM : MarketChart C A M) {g h : V → J → ℝ}
    (hg : Constraints C A g) (hh : Constraints C A h)
    (hx : reconstruct C A g ∈ M.core) (hy : reconstruct C A h ∈ M.core)
    {β : ℝ} (hb : 0 ≤ β) :
    reconstruct C A (clipped C g h β) ∈ M.core ∧
    (∀ v j, v ≠ C.root → min (reconstruct C A g (v,j)) (reconstruct C A h (v,j)+β) ≤
        reconstruct C A (clipped C g h β) (v,j)) ∧
    ∀ j, max (reconstruct C A g (C.root,j))
      (reconstruct C A h (C.root,j)-((Fintype.card V : ℝ)-1)*β) ≤
      reconstruct C A (clipped C g h β) (C.root,j) := by
  have hx0 := ((gm_mem_core_iff M _).1 hx).1
  have hy0 := ((gm_mem_core_iff M _).1 hy).1
  have hf := clipped_offroot C A (g := g) (h := h) β
  have hr := clipped_root C A hg hh hb
  refine ⟨reconstruct_mem_core C A hM (clipped_constraints C A hg hh hb) ?_,
    fun v j _ => hf v j,hr⟩
  rintro ⟨v,j⟩
  by_cases hv : v = C.root
  · subst v
    exact (hx0 _).trans ((le_max_left _ _).trans (hr j))
  · exact (le_min (hx0 _) (add_nonneg (hy0 _) hb)).trans (hf v j)


theorem subtree_erase_sum (v : V) (f : V → ℝ) :
    (∑ b ∈ (C.subtree v).erase v, f b) =
      ∑ b ∈ childSet C v, ∑ w ∈ C.subtree b, f w := by
  have h := Finset.sum_erase_add (s := C.subtree v) (f := f) (C.self_mem v)
  have hp := C.sum_partition f v
  change (∑ w ∈ C.subtree v, f w) =
    f v + ∑ b ∈ childSet C v, ∑ w ∈ C.subtree b, f w at hp
  linarith

def canonicalCoord (p : V × J → ℝ) (v : V) (j : J) : ℝ :=
  (∑ u ∈ C.subtree v, p (u,j)) -
    ∑ b ∈ (C.subtree v).erase v, diag A b j

theorem reconstruct_canonical (p : V × J → ℝ) : reconstruct C A (canonicalCoord C A p) = p := by
  funext i
  obtain ⟨v,j⟩ := i
  unfold reconstruct canonicalCoord
  simp only
  rw [Finset.sum_sub_distrib,subtree_erase_sum C v (fun b => diag A b j)]
  have hpay := C.sum_partition (fun w => p (w,j)) v
  change (∑ w ∈ C.subtree v, p (w,j)) =
    p (v,j) + ∑ b ∈ childSet C v, ∑ w ∈ C.subtree b, p (w,j) at hpay
  have hedge :
      (∑ b ∈ childSet C v, ∑ w ∈ C.subtree b, diag A w j) =
      (∑ b ∈ childSet C v, ∑ w ∈ (C.subtree b).erase b, diag A w j) +
        ∑ b ∈ childSet C v, diag A b j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    exact (Finset.sum_erase_add (s := C.subtree b) (f := fun w => diag A w j) (C.self_mem b)).symm
  linarith

theorem chart_diag_tight {M : GMarket V J} (hM : MarketChart C A M)
    {p : V × J → ℝ} (hp : p ∈ M.core) (j : J) :
    gpay p (fun _ => j) = ∑ b ∈ nonroot C.root, diag A b j := by
  have h := (gm_mem_core_iff M p).1 hp
  have hpay : ∑ j : J, gpay p (fun _ => j) = ∑ i, p i := by
    unfold gpay
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hall (k : J) : (∑ b ∈ nonroot C.root, diag A b k) ≤ gpay p (fun _ => k) :=
    (hM.1 (fun _ => k)).symm ▸ h.2.1 _
  have hz : (∑ k : J, (gpay p (fun _ => k) - (∑ b ∈ nonroot C.root, diag A b k))) = 0 := by
    rw [Finset.sum_sub_distrib,hpay,h.2.2,hM.2,sub_self]
  have heq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.2 (hall k))).1 hz j
    (Finset.mem_univ j)
  exact sub_eq_zero.1 heq

theorem canonical_root {M : GMarket V J} (hM : MarketChart C A M)
    {p : V × J → ℝ} (hp : p ∈ M.core) (j : J) :
    canonicalCoord C A p C.root j = 0 := by
  unfold canonicalCoord
  rw [C.root_univ]
  have H : (univ.erase C.root : Finset V) = nonroot C.root := by ext v; simp [nonroot]
  rw [H]
  exact sub_eq_zero.2 (chart_diag_tight C A hM hp j)

theorem constraints_of_reconstruct_core {M : GMarket V J} (hM : MarketChart C A M)
    {g : V → J → ℝ} (hg : ∀ j, g C.root j = 0) (hp : reconstruct C A g ∈ M.core) :
    Constraints C A g := by
  refine ⟨hg,?_⟩
  intro b hb i j
  let t : V → J := fun v => if v ∈ C.subtree b then i else j
  have hs := ((gm_mem_core_iff M _).1 hp).2.1 t
  rw [hM.1 t,reconstruct_pay C A g hg t] at hs
  let F : V → ℝ := fun v => g v (t v) - g v (t (C.parent v)) +
    diag A v (t (C.parent v)) - A v (t (C.parent v)) (t v)
  have hsum : 0 ≤ ∑ v ∈ nonroot C.root, F v := by
    unfold F
    rw [Finset.sum_sub_distrib]
    linarith
  have hsame (v : V) (hv : v ∈ nonroot C.root) (hn : v ≠ b) : F v = 0 := by
    have hvr : v ≠ C.root := (Finset.mem_filter.1 hv).2
    have ht : t (C.parent v) = t v := by
      unfold t
      have he := C.same_side_other b v hb hvr hn
      by_cases hi : v ∈ C.subtree b
      · simp [hi,he.2 hi]
      · have hp : C.parent v ∉ C.subtree b := fun hp => hi (he.1 hp)
        simp [hp,hi]
    simp [F,ht,diag]
  have hmem : b ∈ nonroot C.root := by simp [nonroot,hb]
  rw [Finset.sum_eq_single_of_mem b hmem hsame] at hsum
  have hx : t b = i := by simp [t,C.self_mem]
  have hy : t (C.parent b) = j := by simp [t,C.parent_outside b hb]
  change 0 ≤ g b (t b) - g b (t (C.parent b)) + diag A b (t (C.parent b)) -
    A b (t (C.parent b)) (t b) at hsum
  rw [hx,hy] at hsum
  linarith

theorem core_iff_canonical_constraints {M : GMarket V J} (hM : MarketChart C A M)
    (p : V × J → ℝ) :
    p ∈ M.core ↔ Constraints C A (canonicalCoord C A p) ∧ ∀ i, 0 ≤ p i := by
  constructor
  · intro h
    refine ⟨constraints_of_reconstruct_core C A hM (canonical_root C A hM h) ?_,
      ((gm_mem_core_iff M p).1 h).1⟩
    simpa only [reconstruct_canonical] using h
  · rintro ⟨h,h0⟩
    have hh := reconstruct_mem_core C A hM h (by simpa only [reconstruct_canonical] using h0)
    simpa only [reconstruct_canonical] using hh

theorem clipping_two_allocations {M : GMarket V J} (hM : MarketChart C A M)
    {x y : V × J → ℝ} (hx : x ∈ M.core) (hy : y ∈ M.core)
    {β : ℝ} (hb : 0 ≤ β) :
    ∃ z ∈ M.core,
      (∀ v j, v ≠ C.root → min (x (v,j)) (y (v,j)+β) ≤ z (v,j)) ∧
      ∀ j, max (x (C.root,j)) (y (C.root,j)-((Fintype.card V : ℝ)-1)*β) ≤ z (C.root,j) := by
  let g := canonicalCoord C A x
  let h := canonicalCoord C A y
  have hg := ((core_iff_canonical_constraints C A hM x).1 hx).1
  have hh := ((core_iff_canonical_constraints C A hM y).1 hy).1
  have hx' : reconstruct C A g ∈ M.core := by simpa only [g,reconstruct_canonical] using hx
  have hy' : reconstruct C A h ∈ M.core := by simpa only [h,reconstruct_canonical] using hy
  obtain ⟨hz,hf,hr⟩ := clipping_core C A hM hg hh hx' hy' hb
  exact ⟨_,hz,by simpa only [g,h,reconstruct_canonical] using hf,
    by simpa only [g,h,reconstruct_canonical] using hr⟩


open scoped Classical in
theorem sorted_improves_at_threshold {n : ℕ} (x z : Fin n → ℝ) (a : ℝ)
    (hsub : ∀ q ≤ a, ∀ i, z i ≤ q → x i ≤ q)
    (i : Fin n) (hxi : x i ≤ a) (hzi : a < z i) :
    LexLtR (upR x) (upR z) := by
  classical
  let X := upR x
  let Z := upR z
  have hmX : Monotone X := Tuple.monotone_sort x
  have hmZ : Monotone Z := Tuple.monotone_sort z
  let L (f : Fin n → ℝ) (q : ℝ) := univ.filter fun i => f i ≤ q
  have hcard (f : Fin n → ℝ) (q : ℝ) : (L (upR f) q).card = (L f q).card :=
    Finset.card_equiv (Tuple.sort f) (by simp [L,upR])
  have hstrict : (L Z a).card < (L X a).card := by
    rw [hcard z a,hcard x a]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i,by simp [L,hxi],by simp [L,not_le_of_gt hzi]⟩
    simp only [L,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact hsub a le_rfl j hj
  have hge (k : Fin n) (hk : X k ≤ a) : X k ≤ Z k := by
    by_contra hnot
    have hlt : Z k < X k := lt_of_not_ge hnot
    let q := Z k
    have hq : q ≤ a := hlt.le.trans hk
    have hpair : (L Z q).card ≤ (L X q).card := by
      rw [hcard z q,hcard x q]
      apply Finset.card_le_card
      intro j hj
      simp only [L,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact hsub q hq j hj
    let before := (univ : Finset (Fin n)).filter fun i => i < k
    let through := (univ : Finset (Fin n)).filter fun i => i ≤ k
    have h1 : L X q ⊆ before := by
      intro j hj
      simp only [L,before,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact lt_of_not_ge (fun hh => (not_le_of_gt hlt) ((hmX hh).trans hj))
    have h2 : through ⊆ L Z q := by
      intro j hj
      simp only [L,through,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact hmZ hj
    have h3 : before ⊂ through :=
      Finset.ssubset_iff_of_subset (fun j hj => by
        simp only [before,through,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
        exact hj.le) |>.2 ⟨k,by simp [through],by simp [before]⟩
    have hd := (Finset.card_le_card h1).trans_lt
      ((Finset.card_lt_card h3).trans_le (Finset.card_le_card h2))
    exact (not_lt_of_ge hpair) hd
  let D := univ.filter fun j => X j ≤ a ∧ X j ≠ Z j
  have hn : D.Nonempty := by
    by_contra hn
    have hAll : L X a ⊆ L Z a := by
      intro j hj
      have hxa : X j ≤ a := (Finset.mem_filter.1 hj).2
      have he : X j = Z j := by
        by_contra hne
        exact hn ⟨j,by simp [D,hxa,hne]⟩
      simp [L,← he,hxa]
    exact (not_lt_of_ge (Finset.card_le_card hAll)) hstrict
  let k := D.min' hn
  have hk : X k ≤ a ∧ X k ≠ Z k := (Finset.mem_filter.1 (D.min'_mem hn)).2
  refine ⟨k,?_,lt_of_le_of_ne (hge k hk.1) hk.2⟩
  intro j hj
  by_contra he
  have hxj := (hmX hj.le).trans hk.1
  have hmem : j ∈ D := Finset.mem_filter.2 ⟨by simp,hxj,he⟩
  exact (not_le_of_gt hj) (D.min'_le j hmem)

theorem leximin_root_protected {M : GMarket V J} (hM : MarketChart C A M)
    {x : V × J → ℝ} (hx : IsLeximinR M.core x)
    (j : J) {H : ℝ} (hH : IsCoreMaxIn M.core (C.root,j) H) :
    H / (Fintype.card V : ℝ) ≤ x (C.root,j) := by
  let K : ℝ := Fintype.card V
  let a := x (C.root,j)
  have hK : 0 < K := by
    have h : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨C.root⟩
    change (0:ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast h
  change H / K ≤ a
  by_contra! hh
  have ha : 0 ≤ a := ((gm_mem_core_iff M x).1 hx.1).1 _
  let b := (a + H/K)/2
  have hab : a < b := by dsimp [b]; linarith
  have hbH : b < H/K := by dsimp [b]; linarith
  have hb : 0 ≤ b := ha.trans hab.le
  obtain ⟨y,hy,hyH⟩ := hH.1
  obtain ⟨z,hz,ho,hr⟩ := clipping_two_allocations C A hM hx.1 hy hb
  have hroot : a < z (C.root,j) := by
    have hlow := (le_max_right _ _).trans (hr j)
    rw [hyH] at hlow
    have hgt := (lt_div_iff₀ hK).1 hbH
    change H - (K-1)*b ≤ z (C.root,j) at hlow
    nlinarith
  have hzneq : z ≠ x := fun e => (ne_of_gt hroot) (congrFun e _)
  let e := Fintype.equivFin (V × J)
  have hn := hx.2 z hz hzneq e
  have hsub (q : ℝ) (hq : q ≤ a) (p : V × J) (hp : z p ≤ q) : x p ≤ q := by
    rcases p with ⟨v,k⟩
    by_cases hv : v = C.root
    · subst v
      exact (le_max_left _ _).trans ((hr k).trans hp)
    · have hy0 := ((gm_mem_core_iff M y).1 hy).1 (v,k)
      have hby : q < y (v,k)+b := by linarith
      have hmin := (ho v k hv).trans hp
      exact (min_le_iff.1 hmin).resolve_right (not_le_of_gt hby)
  let X : Fin (Fintype.card (V × J)) → ℝ := fun k => x (e.symm k)
  let Z : Fin (Fintype.card (V × J)) → ℝ := fun k => z (e.symm k)
  have hpos : LexLtR (upR X) (upR Z) :=
    sorted_improves_at_threshold X Z a
      (fun q hq k hk => hsub q hq (e.symm k) hk) (e (C.root,j))
      (by simp [X,a]) (by simpa [Z] using hroot)
  change LexLtR (upR Z) (upR X) at hn
  obtain ⟨l,hl,hle⟩ := hpos
  obtain ⟨k,hk,hke⟩ := hn
  rcases lt_trichotomy l k with h | h | h
  · exact (ne_of_lt hle) ((hk l h).symm)
  · subst l
    exact (lt_asymm hle hke)
  · exact (ne_of_lt hke) ((hl k h).symm)


theorem sector_optimal_from_chart {M : GMarket V J} (hM : MarketChart C A M)
    (hcore : M.core.Nonempty) (H : J → ℝ)
    (hH : ∀ j, IsCoreMaxIn M.core (C.root,j) (H j)) :
    ∃ p ∈ M.core, ∀ j, p (C.root,j) = H j := by
  have hfin (S : Finset J) : ∃ p ∈ M.core, ∀ j ∈ S, p (C.root,j) = H j := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨p,hp⟩ := hcore
      exact ⟨p,hp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨p,hp,hSp⟩ := ih
      obtain ⟨y,hy,he⟩ := (hH i).1
      obtain ⟨z,hz,_,hroot⟩ := clipping_two_allocations C A hM hp hy (by norm_num : (0:ℝ) ≤ 0)
      have hz_i : H i ≤ z (C.root,i) := by
        simpa [he] using (le_max_right _ _).trans (hroot i)
      refine ⟨z,hz,fun j hj => le_antisymm ((hH j).2 z hz) ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hz_i
      · rw [← hSp j hj]
        exact (le_max_left _ _).trans (hroot j)
  obtain ⟨p,hp,hp'⟩ := hfin univ
  exact ⟨p,hp,fun j => hp' j (Finset.mem_univ j)⟩

structure EdgeDuals (C : RootedChart V) (A : V → J → J → ℝ) where
  left : V → J → ℝ
  right : V → J → ℝ
  left_nonneg : ∀ b j, 0 ≤ left b j
  right_nonneg : ∀ b j, 0 ≤ right b j
  bound : ∀ b, b ≠ C.root → ∀ i j, A b i j ≤ left b i + right b j
  total : ∀ b, b ≠ C.root →
    (∑ j, (left b j + right b j)) = ∑ j, diag A b j

def dualPay (d : EdgeDuals C A) (i : V × J) : ℝ :=
  (if i.1 = C.root then 0 else d.right i.1 i.2) +
    ∑ b ∈ childSet C i.1, d.left b i.2

theorem dualPay_nonneg (d : EdgeDuals C A) (i : V × J) : 0 ≤ dualPay C A d i := by
  apply add_nonneg
  · split
    · exact le_rfl
    · exact d.right_nonneg _ _
  · exact Finset.sum_nonneg (fun b _ => d.left_nonneg b _)

theorem dualPay_team (d : EdgeDuals C A) (t : V → J) :
    gpay (dualPay C A d) t =
      ∑ b ∈ nonroot C.root, (d.left b (t (C.parent b)) + d.right b (t b)) := by
  unfold gpay dualPay
  simp only [Finset.sum_add_distrib]
  rw [sum_childSet C]
  have H : (∑ v, if v = C.root then 0 else d.right v (t v)) =
      ∑ b ∈ nonroot C.root, d.right b (t b) := by
    unfold nonroot
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v = C.root <;> simp [h]
  rw [H]
  ring

theorem dualPay_total (d : EdgeDuals C A) :
    (∑ i, dualPay C A d i) = ∑ j : J, ∑ b ∈ nonroot C.root, diag A b j := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ j : J, gpay (dualPay C A d) (fun _ => j)) = _
  simp only [dualPay_team C A d]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := nonroot C.root)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  exact d.total b ((Finset.mem_filter.1 hb).2)

theorem value_le_of_cover {M : GMarket V J} {p : V × J → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hc : ∀ t, M.worth t ≤ gpay p t) :
    M.v univ ≤ ∑ i, p i := by
  classical
  unfold GMarket.v
  apply Finset.sup'_le
  intro P hp
  obtain ⟨_,hm,_⟩ := Finset.mem_filter.1 hp
  calc
    (∑ t ∈ P, M.worth t) ≤ ∑ t ∈ P, gpay p t := Finset.sum_le_sum fun t _ => hc t
    _ = ∑ i ∈ P.biUnion gmembers, p i := ((gm_sum_biUnion p).2 P hm).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)

include C in
theorem diagonal_value_lower {M : GMarket V J} :
    (∑ j : J, M.worth (fun _ => j)) ≤ M.v univ := by
  classical
  let P := (univ : Finset J).image (fun j => (fun _ : V => j))
  have inj : Function.Injective (fun j : J => (fun _ : V => j)) := fun i j e => congrFun e C.root
  have hm : GIsMatching P := by
    intro a ha b hb hne v
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 hb
    exact fun e => hne (by cases e; rfl)
  have h := (gm_worth_le_v M).2 P univ hm (fun _ _ => Finset.subset_univ _)
  dsimp only [P] at h
  simpa only [Finset.sum_image (fun i _ j _ h => inj h)] using h

theorem from_edge_duals {M : GMarket V J}
    (hWorth : ∀ t, M.worth t = ∑ b ∈ nonroot C.root, A b (t (C.parent b)) (t b))
    (d : EdgeDuals C A) : MarketChart C A M ∧ dualPay C A d ∈ M.core := by
  have hCover (t : V → J) : M.worth t ≤ gpay (dualPay C A d) t := by
    rw [hWorth,dualPay_team C A d]
    exact Finset.sum_le_sum (fun _ hb => d.bound _ (Finset.mem_filter.1 hb).2 _ _)
  have hu := value_le_of_cover (dualPay_nonneg C A d) hCover
  rw [dualPay_total C A d] at hu
  have hl := diagonal_value_lower C (M := M)
  simp only [hWorth] at hl
  change (∑ j : J, ∑ b ∈ nonroot C.root, diag A b j) ≤ M.v univ at hl
  have hT := le_antisymm hu hl
  refine ⟨⟨hWorth,hT⟩,(gm_mem_core_iff M _).2 ⟨dualPay_nonneg C A d,hCover,?_⟩⟩
  rw [dualPay_total C A d,hT]


def MarketEdge (M : GMarket V J) (b : V) (i j : J) : ℝ :=
  M.A (C.parent b) b i j + M.A b (C.parent b) j i

def Orientation (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v →
    (u ≠ C.root ∧ C.parent u = v) ∨ (v ≠ C.root ∧ C.parent v = u)

theorem no_two_parents (u v : V) (hu : u ≠ C.root ∧ C.parent u = v)
    (hv : v ≠ C.root ∧ C.parent v = u) : False := by
  have hne : v ≠ u := by
    intro h
    have hm : C.parent u ∈ C.subtree u := by rw [hu.2,h]; exact C.self_mem u
    exact C.parent_outside u hu.1 hm
  have h := (C.same_side_other u v hu.1 hv.1 hne).1 (by rw [hv.2]; exact C.self_mem u)
  exact C.parent_outside u hu.1 (hu.2.symm ▸ h)

theorem worth_of_orientation (M : GMarket V J) (G : SimpleGraph V)
    (hG : M.OnGraph G) (hO : Orientation C G) (t : V → J) :
    M.worth t = ∑ b ∈ nonroot C.root, MarketEdge C M b (t (C.parent b)) (t b) := by
  classical
  have each (u v : V) :
      M.A u v (t u) (t v) =
        (if v ≠ C.root ∧ C.parent v = u then M.A u v (t u) (t v) else 0) +
        (if u ≠ C.root ∧ C.parent u = v then M.A u v (t u) (t v) else 0) := by
    by_cases hu : u ≠ C.root ∧ C.parent u = v <;>
      by_cases hv : v ≠ C.root ∧ C.parent v = u
    · exact (no_two_parents C u v hu hv).elim
    · simp [hu,hv]
    · simp [hu,hv]
    · have hz : M.A u v (t u) (t v) = 0 := by
        by_contra h
        rcases hO u v (hG.1 u v _ _ h) with he | he
        · exact hu he
        · exact hv he
      simp [hu,hv,hz]
  unfold GMarket.worth
  have hsum : (∑ u, ∑ v, M.A u v (t u) (t v)) =
      ∑ u, ∑ v, ((if v ≠ C.root ∧ C.parent v = u then M.A u v (t u) (t v) else 0) +
        (if u ≠ C.root ∧ C.parent u = v then M.A u v (t u) (t v) else 0)) := by
    exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => each u v))
  rw [hsum]
  simp only [Finset.sum_add_distrib]
  have HL : (∑ u, ∑ v, if v ≠ C.root ∧ C.parent v = u then M.A u v (t u) (t v) else 0) =
      ∑ b ∈ nonroot C.root, M.A (C.parent b) b (t (C.parent b)) (t b) := by
    simpa only [childSet,children,Finset.sum_filter] using
      sum_childSet C (fun u v => M.A u v (t u) (t v))
  have HR : (∑ u, ∑ v, if u ≠ C.root ∧ C.parent u = v then M.A u v (t u) (t v) else 0) =
      ∑ b ∈ nonroot C.root, M.A b (C.parent b) (t b) (t (C.parent b)) := by
    rw [Finset.sum_comm]
    simpa only [childSet,children,Finset.sum_filter] using
      sum_childSet C (fun u v => M.A v u (t v) (t u))
  rw [HL,HR]
  simp only [MarketEdge,Finset.sum_add_distrib]

theorem chart_of_orientation_and_duals (M : GMarket V J) (G : SimpleGraph V)
    (hG : M.OnGraph G) (hO : Orientation C G) (d : EdgeDuals C (MarketEdge C M)) :
    MarketChart C (MarketEdge C M) M ∧ dualPay C (MarketEdge C M) d ∈ M.core :=
  from_edge_duals C _ (worth_of_orientation C M G hG hO) d


theorem leximin_protected_of_charts {M : GMarket V J} {x H : V × J → ℝ}
    (hC : ∀ v, ∃ C : RootedChart V, C.root = v ∧ MarketChart C (MarketEdge C M) M)
    (hx : IsLeximinR M.core x) (hH : ∀ i, IsCoreMaxIn M.core i (H i)) :
    ProtectedR H (1 / (Fintype.card V : ℝ)) x := by
  rintro ⟨v,j⟩
  obtain ⟨C,hcv,hchart⟩ := hC v
  subst v
  have h := leximin_root_protected C (MarketEdge C M) hchart hx j (hH (C.root,j))
  change (1/(Fintype.card V : ℝ))*H (C.root,j) ≤ x (C.root,j)
  convert h using 1
  ring

#print axioms core_iff_canonical_constraints
#print axioms clipping_two_allocations
#print axioms leximin_root_protected
#print axioms sector_optimal_from_chart
#print axioms from_edge_duals
#print axioms chart_of_orientation_and_duals
#print axioms leximin_protected_of_charts

end
end TriMarket.Gaps.TreeCut

