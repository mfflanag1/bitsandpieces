import ResultsWave1.P6.Procedure

/-!
# Cores, stability and the six-player counterexample (Sections 2.1, 3 and 4)

Players are `Fin n`; **paper player `i` is `Fin` index `i - 1`** (so paper coalition
`{1,5}` is `{0,4}`).  Allocations are real vectors `Fin n → ℝ` and games are real-valued,
as in the paper.  Rational games are read over `ℝ` through `castGame`.
-/

namespace P6

open Finset

variable {n : ℕ}

/-- `x(S)`. -/
abbrev xs (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, x i

/-- The upper core `UC(v)`. -/
def UpperCore (v : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) := {x | ∀ S, v S ≤ xs x S}

/-- The core `Core(v)`. -/
def Core (v : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ UpperCore v ∧ xs x univ = v univ}

/-- The imputations `I(v)`. -/
def Imputation (v : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | xs x univ = v univ ∧ ∀ i, v {i} ≤ x i}

/-- `x` dominates `y` via the nonempty coalition `S`. -/
def Dominates (v : Finset (Fin n) → ℝ) (x y : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, y i < x i) ∧ xs x S ≤ v S

/-- Stable core: nonempty, and every imputation outside the core is dominated by a core
allocation (the paper's definition; domination is between imputations, and core
allocations are imputations). -/
def HasStableCore (v : Finset (Fin n) → ℝ) : Prop :=
  (Core v).Nonempty ∧
    ∀ y ∈ Imputation v, y ∉ Core v → ∃ x ∈ Core v, ∃ S, Dominates v x y S

def IsExact (v : Finset (Fin n) → ℝ) : Prop := ∀ S, ∃ x ∈ Core v, xs x S = v S

/-- Large core (Sharkey). -/
def LargeCore (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ y ∈ UpperCore v, ∃ x ∈ Core v, x ≤ y

def IsMonotone (v : Finset (Fin n) → ℝ) : Prop := ∀ S T, S ⊆ T → v S ≤ v T

def IsSuperadditive (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T, Disjoint S T → v S + v T ≤ v (S ∪ T)

/-! ## Lemma 2: additive translations -/

/-- `w + c`. -/
def translate (w : Finset (Fin n) → ℝ) (c : Fin n → ℝ) : Finset (Fin n) → ℝ :=
  fun S => w S + xs c S

lemma xs_add (x c : Fin n → ℝ) (S : Finset (Fin n)) : xs (x + c) S = xs x S + xs c S := by
  simp [xs, sum_add_distrib]

lemma mem_core_translate {w : Finset (Fin n) → ℝ} {c x : Fin n → ℝ} :
    x + c ∈ Core (translate w c) ↔ x ∈ Core w := by
  simp only [Core, UpperCore, translate, Set.mem_setOf_eq, xs_add, add_le_add_iff_right,
    add_left_inj]

lemma mem_imputation_translate {w : Finset (Fin n) → ℝ} {c x : Fin n → ℝ} :
    x + c ∈ Imputation (translate w c) ↔ x ∈ Imputation w := by
  simp only [Imputation, translate, Set.mem_setOf_eq, xs_add, add_left_inj, Pi.add_apply]
  simp [xs]

lemma dominates_translate {w : Finset (Fin n) → ℝ} {c x y : Fin n → ℝ} {S} :
    Dominates (translate w c) (x + c) (y + c) S ↔ Dominates w x y S := by
  simp only [Dominates, translate, xs_add, Pi.add_apply, add_lt_add_iff_right,
    add_le_add_iff_right]

/-- **Lemma 2** (exactness part). -/
theorem isExact_translate {w : Finset (Fin n) → ℝ} (c : Fin n → ℝ) (hw : IsExact w) :
    IsExact (translate w c) := by
  intro S
  obtain ⟨x, hx, hxS⟩ := hw S
  exact ⟨x + c, mem_core_translate.mpr hx, by simp [xs_add, translate, hxS]⟩

/-- **Lemma 2** (stable-core part). -/
theorem hasStableCore_translate {w : Finset (Fin n) → ℝ} (c : Fin n → ℝ)
    (hw : HasStableCore w) : HasStableCore (translate w c) := by
  obtain ⟨⟨x0, hx0⟩, hdom⟩ := hw
  refine ⟨⟨x0 + c, mem_core_translate.mpr hx0⟩, ?_⟩
  intro y hy hyc
  have hy' : y - c ∈ Imputation w := by
    rw [← mem_imputation_translate (c := c)]; simpa using hy
  have hyc' : y - c ∉ Core w := by
    rw [← mem_core_translate (c := c)]; simpa using hyc
  obtain ⟨x, hx, S, hS⟩ := hdom _ hy' hyc'
  refine ⟨x + c, mem_core_translate.mpr hx, S, ?_⟩
  have := (dominates_translate (c := c)).mpr hS
  simpa using this

/-! ## Lemma 3 for two generators -/

/-- `S ↦ min(a(S), b(S))`. -/
def gen2 (a b : Fin n → ℝ) : Finset (Fin n) → ℝ := fun S => min (xs a S) (xs b S)

section gen2
variable {a b : Fin n → ℝ}

lemma left_mem_core (hab : xs a univ = xs b univ) : a ∈ Core (gen2 a b) :=
  ⟨fun S => min_le_left _ _, by simp [gen2, hab]⟩

lemma right_mem_core (hab : xs a univ = xs b univ) : b ∈ Core (gen2 a b) :=
  ⟨fun S => min_le_right _ _, by simp [gen2, hab]⟩

/-- **Lemma 3** (exactness), for two generators with a common sum. -/
theorem gen2_exact (hab : xs a univ = xs b univ) : IsExact (gen2 a b) := by
  intro S
  rcases le_total (xs a S) (xs b S) with h | h
  · exact ⟨a, left_mem_core hab, (min_eq_left h).symm⟩
  · exact ⟨b, right_mem_core hab, (min_eq_right h).symm⟩

/-- **Lemma 3** (monotone), for two nonnegative generators. -/
theorem gen2_monotone (ha : 0 ≤ a) (hb : 0 ≤ b) : IsMonotone (gen2 a b) := by
  intro S T hST
  exact min_le_min (sum_le_sum_of_subset_of_nonneg hST fun i _ _ => ha i)
    (sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hb i)

/-- **Lemma 3** (superadditive). -/
theorem gen2_superadditive : IsSuperadditive (gen2 a b) := by
  intro S T hST
  simp only [gen2, xs, sum_union hST]
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · exact add_le_add (min_le_right _ _) (min_le_right _ _)

/-- Convex combinations of the generators are core allocations. -/
lemma convex_mem_core (hab : xs a univ = xs b univ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) • a + t • b ∈ Core (gen2 a b) := by
  refine ⟨fun S => ?_, ?_⟩
  · have e : xs ((1 - t) • a + t • b) S = (1 - t) * xs a S + t * xs b S := by
      simp [xs, sum_add_distrib, mul_sum]
    rw [e]
    have := min_le_left (xs a S) (xs b S)
    have := min_le_right (xs a S) (xs b S)
    unfold gen2
    nlinarith
  · simp only [xs, gen2] at hab ⊢
    simp [sum_add_distrib, ← mul_sum, hab]
    ring

end gen2

/-! ## The game `v` of equation (1) -/

/-- `A = (1,1,0,1,3,0)`. -/
def Aq : Fin 6 → ℚ := ![1, 1, 0, 1, 3, 0]
/-- `B = (2,0,1,0,1,2)`. -/
def Bq : Fin 6 → ℚ := ![2, 0, 1, 0, 1, 2]
/-- The rational game `v(S) = min(A(S), B(S))`. -/
def vq (S : Finset (Fin 6)) : ℚ := min (∑ i ∈ S, Aq i) (∑ i ∈ S, Bq i)

def Ar : Fin 6 → ℝ := fun i => (Aq i : ℝ)
def Br : Fin 6 → ℝ := fun i => (Bq i : ℝ)
/-- The game `v` over `ℝ`. -/
def v : Finset (Fin 6) → ℝ := gen2 Ar Br

lemma v_eq_cast : v = castGame vq := by
  funext S; simp [v, gen2, castGame, vq, Ar, Br, xs]

lemma v_val {S : Finset (Fin 6)} {q : ℚ} (h : vq S = q) : v S = q := by
  rw [v_eq_cast]; simp [castGame, h]

lemma Ar_nonneg : 0 ≤ Ar := by intro i; fin_cases i <;> norm_num [Ar, Aq]
lemma Br_nonneg : 0 ≤ Br := by intro i; fin_cases i <;> norm_num [Br, Bq]
lemma AB_sum : xs Ar univ = xs Br univ := by
  simp [xs, Fin.sum_univ_six, Ar, Br, Aq, Bq]; norm_num

lemma v_univ : v univ = 6 := by
  rw [v_val (q := 6) (by decide +kernel)]; norm_num

/-- `v` is exact, monotone and superadditive, and `A, B ∈ Core(v)` (from Lemma 3). -/
theorem v_exact : IsExact v := gen2_exact AB_sum
theorem v_monotone : IsMonotone v := gen2_monotone Ar_nonneg Br_nonneg
theorem v_superadditive : IsSuperadditive v := gen2_superadditive
theorem A_mem_core : Ar ∈ Core v := left_mem_core AB_sum
theorem B_mem_core : Br ∈ Core v := right_mem_core AB_sum

/-- `x_t = (1+t, 1-t, t, 1-t, 3-2t, 2t)`. -/
def xt (t : ℝ) : Fin 6 → ℝ := ![1 + t, 1 - t, t, 1 - t, 3 - 2 * t, 2 * t]

lemma xt_eq (t : ℝ) : xt t = (1 - t) • Ar + t • Br := by
  funext i; fin_cases i <;> simp [xt, Ar, Br, Aq, Bq] <;> ring

lemma xt_mem_core {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : xt t ∈ Core v := by
  rw [xt_eq]; exact convex_mem_core AB_sum h0 h1

/-- A core inequality `v(S) ≤ x(S)` for an explicit `S` with known rational worth. -/
lemma core_le {x : Fin 6 → ℝ} (hx : x ∈ UpperCore v) (S : Finset (Fin 6)) {q : ℚ}
    (hq : vq S = q) : (q : ℝ) ≤ xs x S := by
  have := hx S; rwa [v_val hq] at this

lemma xs_univ6 (x : Fin 6 → ℝ) : xs x univ = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp [xs, Fin.sum_univ_six]

/-- **Proposition 2**: `Core(v) = {x_t : 0 ≤ t ≤ 1}`. -/
theorem core_v : Core v = {x | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = xt t} := by
  ext y
  constructor
  · rintro ⟨hy, hN⟩
    rw [xs_univ6, v_univ] at hN
    have h0 := core_le hy {0} (q := 1) (by decide +kernel)
    have h1 := core_le hy {1} (q := 0) (by decide +kernel)
    have h2 := core_le hy {2} (q := 0) (by decide +kernel)
    have h3 := core_le hy {3} (q := 0) (by decide +kernel)
    have h4 := core_le hy {4} (q := 1) (by decide +kernel)
    have h5 := core_le hy {5} (q := 0) (by decide +kernel)
    have h01 := core_le hy {0, 1} (q := 2) (by decide +kernel)
    have h23 := core_le hy {2, 3} (q := 1) (by decide +kernel)
    have h45 := core_le hy {4, 5} (q := 3) (by decide +kernel)
    have h12 := core_le hy {1, 2} (q := 1) (by decide +kernel)
    have h03 := core_le hy {0, 3} (q := 2) (by decide +kernel)
    have h024 := core_le hy {0, 2, 4} (q := 4) (by decide +kernel)
    have h135 := core_le hy {1, 3, 5} (q := 2) (by decide +kernel)
    simp [xs] at h0 h1 h2 h3 h4 h5 h01 h23 h45 h12 h03 h024 h135
    refine ⟨y 0 - 1, by linarith, by linarith, ?_⟩
    funext i
    fin_cases i <;> simp [xt] <;> linarith
  · rintro ⟨t, h0, h1, rfl⟩
    exact xt_mem_core h0 h1

lemma imputation_bounds {y : Fin 6 → ℝ} (hy : y ∈ Imputation v) :
    y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 6 ∧ 1 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧
      1 ≤ y 4 ∧ 0 ≤ y 5 := by
  obtain ⟨hN, hi⟩ := hy
  rw [xs_univ6, v_univ] at hN
  have e : ∀ (i : Fin 6) (q : ℚ), vq {i} = q → (q : ℝ) ≤ y i := fun i q hq => by
    have := hi i; rwa [v_val hq] at this
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using e 0 1 (by decide +kernel)
  · simpa using e 1 0 (by decide +kernel)
  · simpa using e 2 0 (by decide +kernel)
  · simpa using e 3 0 (by decide +kernel)
  · simpa using e 4 1 (by decide +kernel)
  · simpa using e 5 0 (by decide +kernel)

/-- `y` is dominated by some core allocation. -/
def DomByCore (y : Fin 6 → ℝ) : Prop := ∃ x ∈ Core v, ∃ S, Dominates v x y S

lemma dom_of_xt {y : Fin 6 → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (S : Finset (Fin 6))
    (hS : S.Nonempty) (hlt : ∀ i ∈ S, y i < xt t i) (hle : xs (xt t) S ≤ v S) :
    DomByCore y :=
  ⟨xt t, xt_mem_core h0 h1, S, hS, hlt, hle⟩

/-- **Lemma 4** (the five pairs), in the form used in the proof of Theorem 1: an imputation
not dominated by a core allocation satisfies the five pair inequalities. -/
theorem pair_bounds {y : Fin 6 → ℝ} (hy : y ∈ Imputation v) (hnd : ¬ DomByCore y) :
    2 ≤ y 0 + y 1 ∧ 1 ≤ y 2 + y 3 ∧ 3 ≤ y 4 + y 5 ∧ 1 ≤ y 1 + y 2 ∧ 2 ≤ y 0 + y 3 := by
  obtain ⟨_, b0, b1, b2, b3, b4, b5⟩ := imputation_bounds hy
  have v01 : v {0, 1} = 2 := by rw [v_val (q := 2) (by decide +kernel)]; norm_num
  have v23 : v {2, 3} = 1 := by rw [v_val (q := 1) (by decide +kernel)]; norm_num
  have v45 : v {4, 5} = 3 := by rw [v_val (q := 3) (by decide +kernel)]; norm_num
  have v12 : v {1, 2} = 1 := by rw [v_val (q := 1) (by decide +kernel)]; norm_num
  have v03 : v {0, 3} = 2 := by rw [v_val (q := 2) (by decide +kernel)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hcon <;> replace hcon := lt_of_not_ge hcon <;> apply hnd
  · -- pair {1,2}: t = y₁ - 1 + ε/2
    set e := 2 - (y 0 + y 1)
    refine dom_of_xt (t := y 0 - 1 + e / 2) (by linarith) (by linarith) {0, 1} ⟨0, by simp⟩
      ?_ ?_
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xt] <;> linarith
    · rw [v01]; simp [xs, xt]; linarith
  · -- pair {3,4}: t = y₃ + ε/2
    set e := 1 - (y 2 + y 3)
    refine dom_of_xt (t := y 2 + e / 2) (by linarith) (by linarith) {2, 3} ⟨2, by simp⟩ ?_ ?_
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xt] <;> linarith
    · rw [v23]; simp [xs, xt]
  · -- pair {5,6}: 2t = y₆ + ε/2
    set e := 3 - (y 4 + y 5)
    refine dom_of_xt (t := (y 5 + e / 2) / 2) (by linarith) (by linarith) {4, 5} ⟨4, by simp⟩
      ?_ ?_
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xt] <;> linarith
    · rw [v45]; simp [xs, xt]
  · -- pair {2,3}: t = y₃ + ε/2
    set e := 1 - (y 1 + y 2)
    refine dom_of_xt (t := y 2 + e / 2) (by linarith) (by linarith) {1, 2} ⟨1, by simp⟩ ?_ ?_
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xt] <;> linarith
    · rw [v12]; simp [xs, xt]
  · -- pair {1,4}: t = y₁ - 1 + ε/2
    set e := 2 - (y 0 + y 3)
    refine dom_of_xt (t := y 0 - 1 + e / 2) (by linarith) (by linarith) {0, 3} ⟨0, by simp⟩
      ?_ ?_
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xt] <;> linarith
    · rw [v03]; simp [xs, xt]; linarith

/-- The core of `v` is stable (proved directly, as in the proof of Theorem 1). -/
theorem v_stableCore : HasStableCore v := by
  refine ⟨⟨Ar, A_mem_core⟩, ?_⟩
  intro y hy hyc
  by_contra hnd
  apply hyc
  obtain ⟨hN, b0, b1, b2, b3, b4, b5⟩ := imputation_bounds hy
  obtain ⟨p01, p23, p45, p12, p03⟩ := pair_bounds hy hnd
  have v024 : v {0, 2, 4} = 4 := by rw [v_val (q := 4) (by decide +kernel)]; norm_num
  have v135 : v {1, 3, 5} = 2 := by rw [v_val (q := 2) (by decide +kernel)]; norm_num
  -- y = (1+t, 1-t, t, 1-t, 3-r, r) with t = y₃, r = y₆
  have e01 : y 0 + y 1 = 2 := by linarith
  have e23 : y 2 + y 3 = 1 := by linarith
  have e45 : y 4 + y 5 = 3 := by linarith
  have s : y 0 = 1 + y 2 := by linarith
  -- r = 2t
  have hr : y 5 = 2 * y 2 := by
    rcases lt_trichotomy (y 5) (2 * y 2) with h | h | h
    · exfalso; apply hnd
      refine dom_of_xt (t := (y 5 / 2 + y 2) / 2) (by linarith) (by linarith) {1, 3, 5}
        ⟨1, by simp⟩ ?_ ?_
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [xt] <;> linarith
      · rw [v135]; simp [xs, xt]; linarith
    · exact h
    · exfalso; apply hnd
      refine dom_of_xt (t := (y 5 / 2 + y 2) / 2) (by linarith) (by linarith) {0, 2, 4}
        ⟨0, by simp⟩ ?_ ?_
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [xt] <;> linarith
      · rw [v024]; simp [xs, xt]; linarith
  rw [core_v]
  refine ⟨y 2, b2, by linarith, ?_⟩
  funext i
  fin_cases i <;> simp [xt] <;> linarith

/-! ## The egalitarian claims of `v` (Table 1 and equation (3)) -/

set_option maxRecDepth 100000

/-- Round-1 maxima `m^1 = (3/2, 5/4, 4/3, 5/4, 3/2, 3/2)`. -/
theorem round1_maxima :
    ∀ i, mx vq init i = (![3/2, 5/4, 4/3, 5/4, 3/2, 3/2] : Fin 6 → ℚ) i := by
  decide +kernel

/-- Table 1, round 1: `A^1 = {15, 56}`. -/
theorem admColl_one : admColl vq 1 = {{0, 4}, {4, 5}} := by decide +kernel

/-- Table 1, round 1: players 1, 5, 6 are fixed, at `3/2`. -/
theorem round1_fixed : (round vq 1).P = {0, 4, 5} ∧
    (round vq 1).γ 0 = 3/2 ∧ (round vq 1).γ 4 = 3/2 ∧ (round vq 1).γ 5 = 3/2 := by
  decide +kernel

/-- Round-2 maxima of players 2, 3, 4 (`1/2, 1, 1/2`), attained in `{1,2}`, `{1,3,5}`,
`{1,4}`. -/
theorem round2_maxima :
    mx vq (round vq 1) 1 = 1/2 ∧ mx vq (round vq 1) 2 = 1 ∧ mx vq (round vq 1) 3 = 1/2 ∧
    chi vq (round vq 1) {0, 1} 1 = 1/2 ∧ chi vq (round vq 1) {0, 2, 4} 2 = 1 ∧
    chi vq (round vq 1) {0, 3} 3 = 1/2 := by
  decide +kernel

/-- Table 1, round 2: `A^2 = {12, 14, 15, 56, 135, 1256, 1456}`. -/
theorem admColl_two :
    admColl vq 2 = {{0, 1}, {0, 3}, {0, 4}, {4, 5}, {0, 2, 4}, {0, 1, 4, 5}, {0, 3, 4, 5}} := by
  decide +kernel

/-- The procedure ends after two rounds. -/
theorem isTerminal_two : IsTerminal vq 2 := by
  refine ⟨by norm_num, by decide +kernel, ?_⟩
  intro j hj hj2
  obtain rfl : j = 1 := by omega
  decide +kernel

/-- Equation (3): `γ̂ = (3/2, 1/2, 1, 1/2, 3/2, 3/2)`. -/
theorem claims_v : ∀ i, claims vq 2 i = (![3/2, 1/2, 1, 1/2, 3/2, 3/2] : Fin 6 → ℚ) i := by
  decide +kernel

/-- Equation (3): `γ̂(N) = 13/2 > 6 = v(N)`. -/
theorem claims_v_sum : ∑ i, claims vq 2 i = 13/2 ∧ vq univ = 6 := by decide +kernel

/-- `N ∉ A^2`. -/
theorem univ_not_mem_admColl_two : (univ : Finset (Fin 6)) ∉ admColl vq 2 := by
  decide +kernel

theorem vq_not_egalitarianStable : ¬ EgalitarianStable vq := by
  apply not_stable_of_claims_sum_gt isTerminal_two
  rw [claims_v_sum.1, claims_v_sum.2]; norm_num

/-- `v` (over `ℝ`) is not egalitarian stable. -/
theorem v_not_egalitarianStable : ¬ EgalitarianStable v := by
  rw [v_eq_cast, egalitarianStable_cast]; exact vq_not_egalitarianStable

/-- **Theorem 1.** The six-player game `v` is exact, monotone and superadditive, has a
stable core, and is not egalitarian stable. -/
theorem main :
    IsExact v ∧ IsMonotone v ∧ IsSuperadditive v ∧ HasStableCore v ∧
      ¬ EgalitarianStable v :=
  ⟨v_exact, v_monotone, v_superadditive, v_stableCore, v_not_egalitarianStable⟩

/-- After equation (3): `γ̂ ∈ UC(v)`, no `x_t` lies below `γ̂`, so the core of `v` is not
large. -/
theorem claims_mem_upperCore : ∀ S, vq S ≤ ∑ i ∈ S, claims vq 2 i := by decide +kernel

theorem v_not_largeCore : ¬ LargeCore v := by
  intro hL
  set g : Fin 6 → ℝ := fun i => ((claims vq 2 i : ℚ) : ℝ)
  have hg : g ∈ UpperCore v := by
    intro S
    rw [v_eq_cast]
    simp only [castGame, xs, g]
    exact_mod_cast claims_mem_upperCore S
  obtain ⟨x, hx, hxg⟩ := hL g hg
  rw [core_v] at hx
  obtain ⟨t, _, _, rfl⟩ := hx
  have c0 := hxg 0
  have c4 := hxg 4
  have q0 : claims vq 2 0 = 3/2 := by decide +kernel
  have q4 : claims vq 2 4 = 3/2 := by decide +kernel
  have e0 : g 0 = 3/2 := by simp only [g]; rw [q0]; norm_num
  have e4 : g 4 = 3/2 := by simp only [g]; rw [q4]; norm_num
  rw [e0] at c0; rw [e4] at c4
  simp [xt] at c0 c4
  linarith

/-! ## Section 2.3: Mauri Masdeu's five-player exact game -/

def aq : Fin 5 → ℚ := ![1, -1, -1, 0, 0]
def bq : Fin 5 → ℚ := ![0, 1, 0, -1, -1]
def uq (S : Finset (Fin 5)) : ℚ := min (∑ i ∈ S, aq i) (∑ i ∈ S, bq i)
def u : Finset (Fin 5) → ℝ := gen2 (fun i => (aq i : ℝ)) (fun i => (bq i : ℝ))

lemma u_eq_cast : u = castGame uq := by
  funext S; simp [u, gen2, castGame, uq, xs]

theorem u_exact : IsExact u := by
  apply gen2_exact; simp [xs, Fin.sum_univ_five, aq, bq]

/-- `u(N) = -1`; `A^1 = {1, 12, 13, 124, 125}` covers `N`; the procedure ends after one
round with `γ̂ = 0`. -/
theorem u_trace : uq univ = -1 ∧ admColl uq 1 = {{0}, {0, 1}, {0, 2}, {0, 1, 3}, {0, 1, 4}} ∧
    (round uq 1).P = univ ∧ ∀ i, claims uq 1 i = 0 := by
  decide +kernel

theorem u_isTerminal_one : IsTerminal uq 1 :=
  ⟨le_refl 1, u_trace.2.2.1, fun j hj hj' => by omega⟩

/-- The exact five-player game `u` is not egalitarian stable. -/
theorem u_not_egalitarianStable : IsExact u ∧ ¬ EgalitarianStable u := by
  refine ⟨u_exact, ?_⟩
  rw [u_eq_cast, egalitarianStable_cast]
  apply not_stable_of_claims_sum_gt u_isTerminal_one
  rw [u_trace.1]
  simp [u_trace.2.2.2]

end P6
