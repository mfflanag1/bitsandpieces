import Mathlib

/-!
# A two-hop flow game whose core has no source-optimal point

The network is `s → u → t`.  Every arc is owned by a different player.

* Players `0,1,2,3,4` are the source arcs `P, A, G, M, B` (from `s` to `u`), with
  capacities `2, 12, 46, 62, 75`.
* Players `5,…,11` are the sink arcs `Q, R, D, E, F, L, N` (from `u` to `t`), with
  capacities `6, 10, 16, 22, 24, 56, 62`.

The worth of a coalition `K` is the maximum `s`–`t` flow using only the arcs in `K`.
We define it as `v K = min (source capacity in K) (sink capacity in K)` and prove
(`v_isGreatest_flowValue`) that this is exactly the maximum flow value.

Main results:
* `ideal` : the core maxima are `H = (1, 6, 23, 31, 38; 6, 10, 16, 22, 24, 56, 62)`;
* `sources_le` : every core point pays the five sources at most `98` in total;
* `sum_source_ideals` : the source maxima add up to `99`;
* `no_source_optimal` : no core point gives every source its core maximum;
* `AB_le`, `max_AB` : already `x_A + x_B ≤ 43 < 44 = H_A + H_B`;
* `protected_zero` : the core point `U` pays everyone at least a third of `H`.

Every upper bound is proved from an explicit dual certificate: nonnegative integer
multipliers on core constraints (`cert_bound`).  The lower bounds are explicit core
points `U`, `V`, `Y` whose 4096 coalition inequalities are checked by `decide`.
-/

namespace FlowSideOptimal

open Finset

/-- The twelve arc owners. -/
abbrev Player := Fin 12

/-- Arc capacities, in the order `P A G M B | Q R D E F L N`. -/
def cap : Player → ℕ := ![2, 12, 46, 62, 75, 6, 10, 16, 22, 24, 56, 62]

/-- Source arcs are players `0,…,4`. -/
def IsSrc (i : Player) : Prop := i.val < 5

instance : DecidablePred IsSrc := fun i => inferInstanceAs (Decidable (i.val < 5))

/-- Total source capacity of a coalition. -/
def srcCap (K : Finset Player) : ℕ := ∑ i ∈ K.filter IsSrc, cap i

/-- Total sink capacity of a coalition. -/
def snkCap (K : Finset Player) : ℕ := ∑ i ∈ K.filter (fun i => ¬ IsSrc i), cap i

/-- Coalition worth. -/
def v (K : Finset Player) : ℕ := min (srcCap K) (snkCap K)

/-! ## The worth is the maximum flow -/

/-- `f` is an `s`–`t` flow in the two-hop network that uses only arcs of `K`:
capacities are respected, arcs outside `K` carry nothing, and flow is conserved at `u`. -/
def IsFlow (K : Finset Player) (f : Player → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ cap i) ∧ (∀ i, i ∉ K → f i = 0) ∧
    ∑ i ∈ univ.filter IsSrc, f i = ∑ i ∈ univ.filter (fun i => ¬ IsSrc i), f i

/-- Value of a flow: the amount leaving `s`. -/
def flowValue (f : Player → ℝ) : ℝ := ∑ i ∈ univ.filter IsSrc, f i

lemma sum_filter_restrict (K : Finset Player) (p : Player → Prop) [DecidablePred p]
    (f : Player → ℝ) (h : ∀ i, i ∉ K → f i = 0) :
    ∑ i ∈ univ.filter p, f i = ∑ i ∈ K.filter p, f i := by
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro i _ hi
    simp only [mem_filter, not_and] at hi
    by_cases hK : i ∈ K
    · simp_all
    · exact h i hK

lemma flowValue_le {K : Finset Player} {f : Player → ℝ} (hf : IsFlow K f) :
    flowValue f ≤ v K := by
  obtain ⟨hcap, hout, hcons⟩ := hf
  have h1 : flowValue f ≤ srcCap K := by
    unfold flowValue srcCap
    rw [sum_filter_restrict K _ f hout]
    push_cast
    exact Finset.sum_le_sum fun i _ => (hcap i).2
  have h2 : flowValue f ≤ snkCap K := by
    unfold flowValue snkCap
    rw [hcons, sum_filter_restrict K _ f hout]
    push_cast
    exact Finset.sum_le_sum fun i _ => (hcap i).2
  unfold v
  rcases le_total (srcCap K) (snkCap K) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

/-- Scaling every arc of one side of `K` by `m / c` (with `m ≤ c`) gives total `m`. -/
lemma scaled_sum (K : Finset Player) (p : Player → Prop) [DecidablePred p] (m : ℝ)
    (hm : m ≤ ∑ i ∈ K.filter p, (cap i : ℝ)) (hm0 : 0 ≤ m) :
    ∑ i ∈ K.filter p, (cap i : ℝ) * (m / ∑ j ∈ K.filter p, (cap j : ℝ)) = m := by
  rw [← Finset.sum_mul]
  set c := ∑ j ∈ K.filter p, (cap j : ℝ)
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ c from Finset.sum_nonneg fun _ _ => by positivity) with
    hc | hc
  · rw [← hc] at hm ⊢; simp; linarith
  · field_simp

/-- There is a flow of value `v K`. -/
lemma exists_flow (K : Finset Player) : ∃ f, IsFlow K f ∧ flowValue f = v K := by
  set a : ℝ := ∑ j ∈ K.filter IsSrc, (cap j : ℝ)
  set b : ℝ := ∑ j ∈ K.filter (fun i => ¬ IsSrc i), (cap j : ℝ)
  have ha : (srcCap K : ℝ) = a := by simp [srcCap, a]
  have hb : (snkCap K : ℝ) = b := by simp [snkCap, b]
  have hvm : (v K : ℝ) = min a b := by simp [v, ← ha, ← hb]
  set m : ℝ := min a b
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => by positivity
  have hm0 : 0 ≤ m := le_min ha0 hb0
  have hra : 0 ≤ m / a ∧ m / a ≤ 1 := ⟨div_nonneg hm0 ha0, div_le_one_of_le₀ (min_le_left _ _) ha0⟩
  have hrb : 0 ≤ m / b ∧ m / b ≤ 1 := ⟨div_nonneg hm0 hb0, div_le_one_of_le₀ (min_le_right _ _) hb0⟩
  let f : Player → ℝ := fun i =>
    if i ∈ K then (if IsSrc i then (cap i : ℝ) * (m / a) else (cap i : ℝ) * (m / b)) else 0
  have hsrc : ∑ i ∈ univ.filter IsSrc, f i = m := by
    rw [sum_filter_restrict K _ f (fun i hi => by simp [f, hi])]
    have : ∀ i ∈ K.filter IsSrc, f i = (cap i : ℝ) * (m / a) := by
      intro i hi; simp only [mem_filter] at hi; simp [f, hi.1, hi.2]
    rw [Finset.sum_congr rfl this]
    exact scaled_sum K IsSrc m (min_le_left _ _) hm0
  have hsnk : ∑ i ∈ univ.filter (fun i => ¬ IsSrc i), f i = m := by
    rw [sum_filter_restrict K _ f (fun i hi => by simp [f, hi])]
    have : ∀ i ∈ K.filter (fun i => ¬ IsSrc i), f i = (cap i : ℝ) * (m / b) := by
      intro i hi; simp only [mem_filter] at hi; simp [f, hi.1, hi.2]
    rw [Finset.sum_congr rfl this]
    exact scaled_sum K _ m (min_le_right _ _) hm0
  refine ⟨f, ⟨fun i => ?_, fun i hi => by simp [f, hi], by rw [hsrc, hsnk]⟩, ?_⟩
  · have hc : (0:ℝ) ≤ cap i := by positivity
    by_cases hK : i ∈ K
    · by_cases hs : IsSrc i
      · simp only [f, hK, hs, if_true]
        exact ⟨mul_nonneg hc hra.1, mul_le_of_le_one_right hc hra.2⟩
      · simp only [f, hK, hs, if_true, if_false]
        exact ⟨mul_nonneg hc hrb.1, mul_le_of_le_one_right hc hrb.2⟩
    · simp [f, hK]
  · rw [flowValue, hsrc, hvm]

/-- The coalition worth `v K` is the maximum value of an `s`–`t` flow on `K`'s arcs. -/
theorem v_isGreatest_flowValue (K : Finset Player) :
    IsGreatest {r | ∃ f, IsFlow K f ∧ flowValue f = r} (v K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hv⟩ := exists_flow K
    exact ⟨f, hf, hv⟩
  · rintro r ⟨f, hf, rfl⟩
    exact flowValue_le hf

/-! ## The core -/

theorem v_univ : v univ = 196 := by decide

/-- The core of the flow game: efficient allocations covering every coalition. -/
def Core : Set (Player → ℝ) :=
  {x | ∑ i, x i = 196 ∧ ∀ K : Finset Player, (v K : ℝ) ≤ ∑ i ∈ K, x i}

lemma mem_core_of_nat (w : Player → ℕ) (h1 : ∑ i, w i = 196)
    (h2 : ∀ K : Finset Player, v K ≤ ∑ i ∈ K, w i) : (fun i => (w i : ℝ)) ∈ Core := by
  refine ⟨?_, fun K => ?_⟩
  · simp only; exact_mod_cast h1
  · simp only; exact_mod_cast h2 K

/-- Witness `U = (1,6,23,31,37; 3,5,8,11,12,28,31)`. -/
def Un : Player → ℕ := ![1, 6, 23, 31, 37, 3, 5, 8, 11, 12, 28, 31]
/-- Witness `V = (1,5,23,31,38; 3,5,8,11,12,28,31)`. -/
def Vn : Player → ℕ := ![1, 5, 23, 31, 38, 3, 5, 8, 11, 12, 28, 31]
/-- The all-sink cut allocation `Y = (0,0,0,0,0; 6,10,16,22,24,56,62)`. -/
def Yn : Player → ℕ := ![0, 0, 0, 0, 0, 6, 10, 16, 22, 24, 56, 62]

set_option maxRecDepth 100000 in
lemma Un_cov : ∀ K : Finset Player, v K ≤ ∑ i ∈ K, Un i := by decide +kernel
set_option maxRecDepth 100000 in
lemma Vn_cov : ∀ K : Finset Player, v K ≤ ∑ i ∈ K, Vn i := by decide +kernel
set_option maxRecDepth 100000 in
lemma Yn_cov : ∀ K : Finset Player, v K ≤ ∑ i ∈ K, Yn i := by decide +kernel

theorem U_mem : (fun i => (Un i : ℝ)) ∈ Core := mem_core_of_nat Un (by decide) Un_cov
theorem V_mem : (fun i => (Vn i : ℝ)) ∈ Core := mem_core_of_nat Vn (by decide) Vn_cov
theorem Y_mem : (fun i => (Yn i : ℝ)) ∈ Core := mem_core_of_nat Yn (by decide) Yn_cov

/-! ## Dual certificates -/

/-- Coefficient of player `i` in a weighted list of coalitions. -/
def coef (L : List (Finset Player × ℕ)) (i : Player) : ℕ :=
  (L.map fun p => if i ∈ p.1 then p.2 else 0).sum

/-- Weighted worth of a list of coalitions. -/
def wsum (L : List (Finset Player × ℕ)) : ℕ := (L.map fun p => p.2 * v p.1).sum

lemma sum_indicator (Z : Finset Player) (c : ℝ) (x : Player → ℝ) :
    c * ∑ i ∈ Z, x i = ∑ i, (if i ∈ Z then c else 0) * x i := by
  simp [ite_mul, Finset.sum_ite_mem, Finset.mul_sum]

lemma list_pay (L : List (Finset Player × ℕ)) (x : Player → ℝ) :
    (L.map fun p => (p.2 : ℝ) * ∑ i ∈ p.1, x i).sum = ∑ i, (coef L i : ℝ) * x i := by
  induction L with
  | nil => simp [coef]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, ih, coef, sum_indicator p.1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    split_ifs <;> ring

lemma list_worth_le (L : List (Finset Player × ℕ)) {x : Player → ℝ} (hx : x ∈ Core) :
    ((wsum L : ℕ) : ℝ) ≤ (L.map fun p => (p.2 : ℝ) * ∑ i ∈ p.1, x i).sum := by
  induction L with
  | nil => simp [wsum]
  | cons p L ih =>
    simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 p.1) (Nat.cast_nonneg _)) ih

/-- **Soundness of a dual certificate.** If nonnegative integer multipliers `λ_K` on
the coalition constraints satisfy `[i ∈ Z] + Σ_{K ∋ i} λ_K = μ` for every player `i`
and `μ · 196 = b + Σ_K λ_K v(K)`, then every core point pays `Z` at most `b`. -/
theorem cert_bound (L : List (Finset Player × ℕ)) (μ b : ℕ) (Z : Finset Player)
    (hcoef : ∀ i, coef L i + (if i ∈ Z then 1 else 0) = μ) (hb : μ * 196 = b + wsum L)
    {x : Player → ℝ} (hx : x ∈ Core) : ∑ i ∈ Z, x i ≤ b := by
  have e1 := list_pay L x
  have e2 : (1:ℝ) * ∑ i ∈ Z, x i = ∑ i, (if i ∈ Z then (1:ℝ) else 0) * x i :=
    sum_indicator Z 1 x
  have e3 : ∑ i, (coef L i : ℝ) * x i + ∑ i, (if i ∈ Z then (1:ℝ) else 0) * x i
      = (μ : ℝ) * 196 := by
    rw [← Finset.sum_add_distrib, ← hx.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun n : ℕ => (n : ℝ)) (hcoef i)
    push_cast at this
    rw [← this]
    split_ifs <;> ring
  have hb' : (μ : ℝ) * 196 = b + wsum L := by exact_mod_cast hb
  have h4 := list_worth_le L hx
  linarith

/-! ## The certificates -/

/-- The five source arcs `P, A, G, M, B`. -/
def srcSet : Finset Player := {0, 1, 2, 3, 4}

/-- Certificate for `x_P ≤ 1` (coalition `N ∖ {P}`). -/
def certP : List (Finset Player × ℕ) := [({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 1)]

/-- Certificate for `x_A ≤ 6`. -/
def certA : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 1), ({2, 5, 7, 9}, 1), ({2, 8, 9}, 1), ({0, 4, 5, 7, 10}, 1),
   ({0, 2, 3, 5, 6, 7, 8, 10}, 1), ({0, 1, 4, 6, 9, 10}, 2), ({3, 11}, 3),
   ({0, 1, 4, 5, 8, 11}, 1), ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 2)]

/-- Certificate for `x_G ≤ 23`. -/
def certG : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 2), ({2, 5, 7, 9}, 5), ({2, 8, 9}, 1), ({3, 7, 8, 9}, 2),
   ({0, 2, 3, 5, 6, 7, 8, 10}, 6), ({0, 1, 4, 6, 9, 10}, 9), ({3, 11}, 9),
   ({0, 1, 4, 5, 8, 11}, 6), ({1, 2, 4, 7, 10, 11}, 2),
   ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 6)]

/-- Certificate for `x_M ≤ 31`. -/
def certM : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 3), ({2, 5, 7, 9}, 7), ({2, 8, 9}, 2), ({3, 7, 8, 9}, 2),
   ({0, 2, 3, 5, 6, 7, 8, 10}, 8), ({0, 1, 4, 6, 9, 10}, 12), ({3, 11}, 12),
   ({0, 1, 4, 5, 8, 11}, 8), ({1, 2, 4, 7, 10, 11}, 3),
   ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 8)]

/-- Certificate for `x_B ≤ 38`. -/
def certB : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 4), ({2, 5, 7, 9}, 8), ({2, 8, 9}, 3), ({3, 7, 8, 9}, 2),
   ({0, 1, 3, 5, 7, 10}, 1), ({0, 2, 3, 5, 6, 7, 8, 10}, 9), ({0, 1, 4, 6, 9, 10}, 14),
   ({3, 11}, 15), ({0, 1, 4, 5, 8, 11}, 9), ({1, 2, 4, 7, 10, 11}, 3),
   ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 10)]

/-- Certificate for `x_A + x_B ≤ 43`. -/
def certAB : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 4), ({2, 5, 7, 9}, 10), ({2, 8, 9}, 3), ({3, 7, 8, 9}, 3),
   ({0, 2, 3, 5, 6, 7, 8, 10}, 12), ({0, 1, 4, 6, 9, 10}, 17), ({3, 11}, 18),
   ({0, 1, 4, 5, 8, 11}, 11), ({1, 2, 4, 7, 10, 11}, 4),
   ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 11)]

/-- Certificate for `x_P + x_A + x_G + x_M + x_B ≤ 98`. -/
def certSrc : List (Finset Player × ℕ) :=
  [({0, 2, 6, 7, 8}, 9), ({2, 5, 7, 9}, 22), ({2, 8, 9}, 6), ({3, 7, 8, 9}, 7),
   ({0, 2, 3, 5, 6, 7, 8, 10}, 26), ({0, 1, 4, 6, 9, 10}, 38), ({3, 11}, 39),
   ({0, 1, 4, 5, 8, 11}, 25), ({1, 2, 4, 7, 10, 11}, 9),
   ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 26)]

theorem P_le {x : Player → ℝ} (hx : x ∈ Core) : x 0 ≤ 1 := by
  simpa using cert_bound certP 1 1 {0} (by decide) (by decide) hx
theorem A_le {x : Player → ℝ} (hx : x ∈ Core) : x 1 ≤ 6 := by
  simpa using cert_bound certA 6 6 {1} (by decide) (by decide) hx
theorem G_le {x : Player → ℝ} (hx : x ∈ Core) : x 2 ≤ 23 := by
  simpa using cert_bound certG 23 23 {2} (by decide) (by decide) hx
theorem M_le {x : Player → ℝ} (hx : x ∈ Core) : x 3 ≤ 31 := by
  simpa using cert_bound certM 31 31 {3} (by decide) (by decide) hx
theorem B_le {x : Player → ℝ} (hx : x ∈ Core) : x 4 ≤ 38 := by
  simpa using cert_bound certB 37 38 {4} (by decide) (by decide) hx

/-- `x_A + x_B ≤ 43` on the whole core. -/
theorem AB_le {x : Player → ℝ} (hx : x ∈ Core) : x 1 + x 4 ≤ 43 := by
  have h := cert_bound certAB 44 43 {1, 4} (by decide) (by decide) hx
  simpa [Finset.sum_pair (show (1 : Player) ≠ 4 by decide)] using h

/-- Every core point pays the five sources at most `98` in total. -/
theorem sources_le {x : Player → ℝ} (hx : x ∈ Core) : ∑ i ∈ srcSet, x i ≤ 98 := by
  simpa using cert_bound certSrc 99 98 srcSet (by decide) (by decide) hx

/-- Sink `j` gets at most its capacity (certificate: the coalition `N ∖ {j}`). -/
theorem sink_le {x : Player → ℝ} (hx : x ∈ Core) (j : Player) (hj : 5 ≤ j.val) :
    x j ≤ cap j := by
  have hc : ∀ j i : Player, coef [(univ.erase j, 1)] i + (if i ∈ ({j} : Finset Player)
      then 1 else 0) = 1 := by decide
  have hb : ∀ j : Player, 5 ≤ j.val → 1 * 196 = cap j + wsum [(univ.erase j, 1)] := by
    decide
  simpa using cert_bound [(univ.erase j, 1)] 1 (cap j) {j} (hc j) (hb j hj) hx

/-! ## Main statements -/

/-- The core maxima `H`. -/
def H : Player → ℕ := ![1, 6, 23, 31, 38, 6, 10, 16, 22, 24, 56, 62]

/-- `H i` is the maximum of `x i` over the core, for every player `i`. -/
theorem ideal (i : Player) : IsGreatest {r | ∃ x ∈ Core, x i = r} (H i) := by
  fin_cases i
  · exact ⟨⟨_, U_mem, by simp [Un, H]⟩, by rintro r ⟨x, hx, rfl⟩; simpa [H] using P_le hx⟩
  · exact ⟨⟨_, U_mem, by simp [Un, H]⟩, by rintro r ⟨x, hx, rfl⟩; simpa [H] using A_le hx⟩
  · exact ⟨⟨_, U_mem, by simp [Un, H]⟩, by rintro r ⟨x, hx, rfl⟩; simpa [H] using G_le hx⟩
  · exact ⟨⟨_, U_mem, by simp [Un, H]⟩, by rintro r ⟨x, hx, rfl⟩; simpa [H] using M_le hx⟩
  · exact ⟨⟨_, V_mem, by simp [Vn, H]⟩, by rintro r ⟨x, hx, rfl⟩; simpa [H] using B_le hx⟩
  all_goals
    refine ⟨⟨_, Y_mem, by simp [Yn, H]⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact (sink_le hx _ (by decide)).trans_eq (by simp [H, cap])

/-- The source maxima add up to `99`. -/
theorem sum_source_ideals : ∑ i ∈ srcSet, H i = 99 := by decide

/-- The largest total payment to the sources over the core is `98`. -/
theorem max_sources : IsGreatest {r | ∃ x ∈ Core, ∑ i ∈ srcSet, x i = r} 98 := by
  refine ⟨⟨_, U_mem, ?_⟩, ?_⟩
  · simp [srcSet, Un, Finset.sum_insert]; norm_num
  · rintro r ⟨x, hx, rfl⟩; exact sources_le hx

/-- The largest value of `x_A + x_B` over the core is `43`, while `H_A + H_B = 44`. -/
theorem max_AB : IsGreatest {r | ∃ x ∈ Core, x 1 + x 4 = r} 43 ∧ H 1 + H 4 = 44 := by
  refine ⟨⟨⟨_, U_mem, ?_⟩, ?_⟩, by decide⟩
  · simp [Un]; norm_num
  · rintro r ⟨x, hx, rfl⟩; exact AB_le hx

/-- **No source-optimal core point**: no core allocation gives every source at least
its core maximum (indeed, not even both `A` and `B`). -/
theorem no_source_optimal : ¬ ∃ x ∈ Core, ∀ i ∈ srcSet, (H i : ℝ) ≤ x i := by
  rintro ⟨x, hx, h⟩
  have h1 := h 1 (by decide)
  have h4 := h 4 (by decide)
  have := AB_le hx
  simp [H] at h1 h4
  linarith

/-- The protected subsidy for floors `H/3` is zero: the core point `U` already pays
every player at least a third of their core maximum. -/
theorem protected_zero :
    (fun i => (Un i : ℝ)) ∈ Core ∧ ∀ i, (H i : ℝ) ≤ 3 * Un i := by
  refine ⟨U_mem, fun i => ?_⟩
  have : ∀ i, H i ≤ 3 * Un i := by decide
  exact_mod_cast this i

end FlowSideOptimal
