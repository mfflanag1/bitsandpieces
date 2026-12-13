import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.Basic
/-!
# Leximin and leximax points of a set of payoff vectors

General framework for leximin/leximax points of a set of payoff vectors (shared with
the distance-between-leximin-and-leximax formalization). Only `IsLeximin` and
`IsLeximin.min_ge` are used for the tree–cycle results.

* `LexLt a b` : strict lexicographic order on `Fin n → ℚ`.
* `up f`      : nondecreasing rearrangement of `f : Fin n → ℚ` (via `Tuple.sort`).
* `down f`    : nonincreasing rearrangement.
* `IsLeximin K x` : `x ∈ K` and every other `y ∈ K` has a strictly lexicographically
  smaller nondecreasing rearrangement (for every enumeration of the players).
* `IsLeximax K z` : `z ∈ K` and every other `y ∈ K` has a strictly lexicographically
  larger nonincreasing rearrangement.

The two *threshold lemmas* `lexLt_sortedUp_of_threshold` and
`lexLt_sortedDown_of_threshold` turn the level-set arguments of the paper into
lexicographic comparisons of the sorted vectors.
-/

namespace LexCore

open Finset

/-! ## Lexicographic order and sorted rearrangements on `Fin n` -/

section FinN

variable {n : ℕ}

/-- Strict lexicographic order on vectors indexed by `Fin n`. -/
def LexLt (a b : Fin n → ℚ) : Prop :=
  ∃ k : Fin n, (∀ j, j < k → a j = b j) ∧ a k < b k

/-- Nondecreasing rearrangement. -/
noncomputable def up (f : Fin n → ℚ) : Fin n → ℚ := f ∘ Tuple.sort f

/-- Nonincreasing rearrangement. -/
noncomputable def down (f : Fin n → ℚ) : Fin n → ℚ := fun k => up f (Fin.rev k)

lemma up_monotone (f : Fin n → ℚ) : Monotone (up f) := Tuple.monotone_sort f

lemma down_antitone (f : Fin n → ℚ) : Antitone (down f) := by
  intro i j hij
  exact up_monotone f (Fin.rev_le_rev.mpr hij)

/-- Counting is invariant under rearrangement. -/
lemma card_filter_comp_perm (f : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) (p : ℚ → Prop)
    [DecidablePred p] :
    #{j | p (f (σ j))} = #{i | p (f i)} :=
  Finset.card_equiv σ (by simp)

lemma card_up (f : Fin n → ℚ) (p : ℚ → Prop) [DecidablePred p] :
    #{j | p (up f j)} = #{i | p (f i)} :=
  card_filter_comp_perm f _ p

/-- Threshold lemma on `Fin n`: if `x` and `y` agree on every coordinate below `t`
(in either vector), and `y` has more coordinates `≤ t` than `x`, then the sorted
`y` is lexicographically smaller than the sorted `x`. -/
theorem lexLt_up_of_threshold (x y : Fin n → ℚ) (t : ℚ)
    (hx : ∀ i, x i < t → y i = x i) (hy : ∀ i, y i < t → x i = y i)
    (hc : #{i | x i ≤ t} < #{i | y i ≤ t}) : LexLt (up y) (up x) := by
  classical
  set a := up x with ha
  set b := up y with hb
  have hma : Monotone a := up_monotone x
  have hmb : Monotone b := up_monotone y
  have cnta : ∀ s, #{j | a j ≤ s} = #{i | x i ≤ s} := fun s => card_up x (· ≤ s)
  have cntb : ∀ s, #{j | b j ≤ s} = #{i | y i ≤ s} := fun s => card_up y (· ≤ s)
  -- the set of indices where the sorted vectors differ is nonempty
  have hD : (univ.filter fun k => a k ≠ b k).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hab : a = b := funext fun k => by simpa using hne (mem_univ k)
    have := cnta t
    rw [hab, cntb t] at this
    omega
  set k := (univ.filter fun k => a k ≠ b k).min' hD with hk
  have hkmem : a k ≠ b k := by
    have := (univ.filter fun k => a k ≠ b k).min'_mem hD
    simpa [← hk] using this
  have hbefore : ∀ j, j < k → b j = a j := by
    intro j hj
    by_contra hne
    have : k ≤ j := (univ.filter fun k => a k ≠ b k).min'_le j (by simp [Ne.symm hne])
    exact absurd hj (not_lt.mpr this)
  refine ⟨k, hbefore, ?_⟩
  rcases lt_or_gt_of_ne hkmem with hlt | hlt
  · exfalso
    set s := a k with hs
    -- #{b ≤ s} < #{a ≤ s}
    have hsub1 : (univ.filter fun j => b j ≤ s) ⊆ univ.filter fun j => j < k := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hjk
      have := hmb (not_lt.mp hjk)
      linarith
    have hsub2 : (univ.filter fun j => j ≤ k) ⊆ univ.filter fun j => a j ≤ s := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hma hj
    have hss : (univ.filter fun j : Fin n => j < k) ⊂ univ.filter fun j => j ≤ k := by
      refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.mpr ⟨k, by simp, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.le
    have hlt' : #{j | b j ≤ s} < #{j | a j ≤ s} :=
      lt_of_le_of_lt (card_le_card hsub1)
        (lt_of_lt_of_le (card_lt_card hss) (card_le_card hsub2))
    rcases lt_or_ge s t with hst | hts
    · have heq : (univ.filter fun i => x i ≤ s) = univ.filter fun i => y i ≤ s := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; have := hx i (lt_of_le_of_lt h hst); linarith
        · intro h; have := hy i (lt_of_le_of_lt h hst); linarith
      rw [cnta s, cntb s, heq] at hlt'
      exact lt_irrefl _ hlt'
    · have hsub3 : (univ.filter fun j => b j ≤ t) ⊆ univ.filter fun j => a j ≤ t := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        have hjk : j < k := by
          by_contra hjk
          have := hmb (not_lt.mp hjk)
          linarith
        rw [← hbefore j hjk]; exact hj
      have := card_le_card hsub3
      rw [cnta t, cntb t] at this
      omega
  · exact hlt

lemma lexLt_neg_iff (a b : Fin n → ℚ) : LexLt (-a) (-b) ↔ LexLt b a := by
  unfold LexLt
  constructor
  · rintro ⟨k, hk, hlt⟩
    refine ⟨k, fun j hj => ?_, ?_⟩
    · have := hk j hj; simp only [Pi.neg_apply, neg_inj] at this; exact this.symm
    · simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt; exact hlt
  · rintro ⟨k, hk, hlt⟩
    refine ⟨k, fun j hj => ?_, ?_⟩
    · simp [hk j hj]
    · simpa using hlt

/-- The nonincreasing rearrangement of `f` is minus the nondecreasing rearrangement
of `-f`. -/
lemma down_eq_neg_up_neg (f : Fin n → ℚ) : down f = -(up (-f)) := by
  have h1 : Monotone ((-f) ∘ Tuple.sort (-f)) := Tuple.monotone_sort (-f)
  have h2 : Monotone ((-f) ∘ ⇑(Fin.revPerm.trans (Tuple.sort f))) := by
    intro i j hij
    have := up_monotone f (Fin.rev_le_rev.mpr hij)
    simp only [up, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply,
      Pi.neg_apply, neg_le_neg_iff] at this ⊢
    exact this
  have := Tuple.unique_monotone h1 h2
  funext k
  have hk := congrFun this k
  simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, Pi.neg_apply] at hk
  simp only [down, up, Function.comp_apply, Pi.neg_apply]
  rw [hk]; simp

/-- Threshold lemma for the nonincreasing rearrangement. -/
theorem lexLt_down_of_threshold (z y : Fin n → ℚ) (t : ℚ)
    (hz : ∀ i, t < z i → y i = z i) (hy : ∀ i, t < y i → z i = y i)
    (hc : #{i | t ≤ z i} < #{i | t ≤ y i}) : LexLt (down z) (down y) := by
  rw [down_eq_neg_up_neg, down_eq_neg_up_neg, lexLt_neg_iff]
  apply lexLt_up_of_threshold (-z) (-y) (-t)
  · intro i hi; simp only [Pi.neg_apply, neg_lt_neg_iff, neg_inj] at hi ⊢; exact hz i hi
  · intro i hi; simp only [Pi.neg_apply, neg_lt_neg_iff, neg_inj] at hi ⊢; exact hy i hi
  · simpa only [Pi.neg_apply, neg_le_neg_iff] using hc

end FinN

/-! ## Arbitrary finite player sets -/

section General

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Nondecreasing rearrangement of `y : ι → ℚ` with respect to an enumeration `e`.
(It does not depend on `e`, but we never need this: all results below hold for
every enumeration.) -/
noncomputable def sortedUp (e : ι ≃ Fin n) (y : ι → ℚ) : Fin n → ℚ := up (y ∘ e.symm)

/-- Nonincreasing rearrangement with respect to an enumeration `e`. -/
noncomputable def sortedDown (e : ι ≃ Fin n) (y : ι → ℚ) : Fin n → ℚ := down (y ∘ e.symm)

/-- `x` is the leximin point of `K`: it lies in `K`, and every other point of `K`
has a strictly lexicographically smaller nondecreasing rearrangement. In
particular `x` is the unique point of `K` whose nondecreasing rearrangement is
lexicographically maximal. -/
def IsLeximin (K : Set (ι → ℚ)) (x : ι → ℚ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, y ≠ x → ∀ e : ι ≃ Fin (Fintype.card ι),
    LexLt (sortedUp e y) (sortedUp e x)

/-- `z` is the leximax point of `K`: it lies in `K`, and every other point of `K`
has a strictly lexicographically larger nonincreasing rearrangement. -/
def IsLeximax (K : Set (ι → ℚ)) (z : ι → ℚ) : Prop :=
  z ∈ K ∧ ∀ y ∈ K, y ≠ z → ∀ e : ι ≃ Fin (Fintype.card ι),
    LexLt (sortedDown e z) (sortedDown e y)

lemma card_filter_comp_equiv (e : ι ≃ Fin n) (y : ι → ℚ) (p : ℚ → Prop)
    [DecidablePred p] : #{j | p (y (e.symm j))} = #{i | p (y i)} :=
  (Finset.card_equiv e.symm (by simp)).trans rfl

/-- Threshold lemma (leximin form). -/
theorem lexLt_sortedUp_of_threshold (e : ι ≃ Fin n) (x y : ι → ℚ) (t : ℚ)
    (hx : ∀ i, x i < t → y i = x i) (hy : ∀ i, y i < t → x i = y i)
    (hsub : ∀ i, x i ≤ t → y i ≤ t) (j : ι) (hjy : y j ≤ t) (hjx : t < x j) :
    LexLt (sortedUp e y) (sortedUp e x) := by
  classical
  apply lexLt_up_of_threshold _ _ t (fun i hi => hx _ hi) (fun i hi => hy _ hi)
  have h1 := card_filter_comp_equiv e x (· ≤ t)
  have h2 := card_filter_comp_equiv e y (· ≤ t)
  rw [h1, h2]
  apply card_lt_card
  refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.mpr ⟨j, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hsub i hi
  · simpa using hjy
  · simpa using hjx

/-- Threshold lemma (leximax form). -/
theorem lexLt_sortedDown_of_threshold (e : ι ≃ Fin n) (z y : ι → ℚ) (t : ℚ)
    (hz : ∀ i, t < z i → y i = z i) (hy : ∀ i, t < y i → z i = y i)
    (hsub : ∀ i, t ≤ z i → t ≤ y i) (j : ι) (hjy : t ≤ y j) (hjz : z j < t) :
    LexLt (sortedDown e z) (sortedDown e y) := by
  classical
  apply lexLt_down_of_threshold _ _ t (fun i hi => hz _ hi) (fun i hi => hy _ hi)
  have h1 := card_filter_comp_equiv e z (t ≤ ·)
  have h2 := card_filter_comp_equiv e y (t ≤ ·)
  rw [h1, h2]
  apply card_lt_card
  refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.mpr ⟨j, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hsub i hi
  · simpa using hjy
  · simpa using hjz

omit [Fintype ι] in
/-- First entry of the nondecreasing rearrangement is a lower bound. -/
lemma sortedUp_zero_le (e : ι ≃ Fin n) (y : ι → ℚ) (hn : 0 < n) (i : ι) :
    sortedUp e y ⟨0, hn⟩ ≤ y i := by
  unfold sortedUp up
  set σ := Tuple.sort (y ∘ e.symm)
  have hm := Tuple.monotone_sort (y ∘ e.symm)
  have : (y ∘ e.symm ∘ σ) ⟨0, hn⟩ ≤ (y ∘ e.symm ∘ σ) (σ.symm (e i)) :=
    hm (by simp [Fin.le_def])
  simpa using this

/-- A leximin point maximizes the smallest coordinate. -/
theorem IsLeximin.min_ge {K : Set (ι → ℚ)} {x : ι → ℚ} (hx : IsLeximin K x)
    {p : ι → ℚ} (hp : p ∈ K) {c : ℚ} (hc : ∀ i, c ≤ p i) (i : ι) : c ≤ x i := by
  classical
  by_cases hpx : p = x
  · subst hpx; exact hc i
  by_contra hlt
  push Not at hlt
  set e := Fintype.equivFin ι
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨k, hk, hklt⟩ := hx.2 p hp hpx e
  -- the minimum of `x` is below `c`, the minimum of `p` is at least `c`
  have hxmin := sortedUp_zero_le e x hn i
  have hpmin : c ≤ sortedUp e p ⟨0, hn⟩ := by
    unfold sortedUp up; exact hc _
  have hmono : Monotone (sortedUp e x) := up_monotone _
  by_cases hk0 : k = ⟨0, hn⟩
  · subst hk0; linarith
  · have h0 : (⟨0, hn⟩ : Fin _) < k := by
      rcases k with ⟨k, hk'⟩
      simp only [Fin.mk_lt_mk]
      have : k ≠ 0 := fun h => hk0 (by simp [h])
      omega
    have := hk _ h0
    linarith

end General

/-! ## Games, cores and minima of additive games -/

section Games

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The core of a TU game `v` (a function on coalitions). -/
def core (v : Finset ι → ℚ) : Set (ι → ℚ) :=
  {y | ∑ i, y i = v univ ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, y i}

/-- A game is exact if every coalition worth is attained by some core allocation. -/
def IsExact (v : Finset ι → ℚ) : Prop :=
  ∀ S : Finset ι, ∃ y ∈ core v, ∑ i ∈ S, y i = v S

/-- The minimum of `k+1` additive games with weight vectors `u 0, …, u k`. -/
def minGame {k : ℕ} (u : Fin (k + 1) → ι → ℚ) (S : Finset ι) : ℚ :=
  univ.inf' univ_nonempty fun j => ∑ i ∈ S, u j i

/-- The `ℓ¹` distance. -/
def l1dist (x z : ι → ℚ) : ℚ := ∑ i, |x i - z i|

variable {k : ℕ} (u : Fin (k + 1) → ι → ℚ)

lemma le_minGame_iff (S : Finset ι) (c : ℚ) :
    c ≤ minGame u S ↔ ∀ j, c ≤ ∑ i ∈ S, u j i := by
  simp [minGame, Finset.le_inf'_iff]

lemma minGame_le (S : Finset ι) (j : Fin (k + 1)) : minGame u S ≤ ∑ i ∈ S, u j i :=
  Finset.inf'_le _ (mem_univ j)

lemma mem_core_minGame_iff (y : ι → ℚ) :
    y ∈ core (minGame u) ↔
      ∑ i, y i = minGame u univ ∧ ∀ S : Finset ι, ∃ j, ∑ i ∈ S, u j i ≤ ∑ i ∈ S, y i := by
  simp only [core, Set.mem_setOf_eq, minGame, Finset.inf'_le_iff, mem_univ, true_and]

/-- Lower bound on a coalition sum of a core allocation. -/
lemma core_ge {y : ι → ℚ} (hy : y ∈ core (minGame u)) (S : Finset ι) (c : ℚ)
    (hc : ∀ j, c ≤ ∑ i ∈ S, u j i) : c ≤ ∑ i ∈ S, y i :=
  le_trans ((le_minGame_iff u S c).mpr hc) (hy.2 S)

/-- If all generators have the same total `T`, then `v(N) = T`. -/
lemma minGame_univ {T : ℚ} (hT : ∀ j, ∑ i, u j i = T) : minGame u univ = T := by
  apply le_antisymm
  · have := minGame_le u univ 0; rw [hT] at this; exact this
  · rw [le_minGame_iff]; intro j; rw [hT]

/-- Every generator with total `T` lies in the core. -/
lemma gen_mem_core {T : ℚ} (hT : ∀ j, ∑ i, u j i = T) (j : Fin (k + 1)) :
    u j ∈ core (minGame u) :=
  ⟨by rw [minGame_univ u hT, hT], fun S => minGame_le u S j⟩

/-- The game is exact when the generators have a common total. -/
theorem minGame_exact {T : ℚ} (hT : ∀ j, ∑ i, u j i = T) : IsExact (minGame u) := by
  intro S
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := univ) univ_nonempty
    (fun j => ∑ i ∈ S, u j i)
  exact ⟨u j, gen_mem_core u hT j, hj.symm⟩

/-- Singleton worths vanish when generators are nonnegative and every player has a
zero coordinate in some generator. -/
theorem minGame_singleton (hnn : ∀ j i, 0 ≤ u j i) (hz : ∀ i, ∃ j, u j i = 0) (i : ι) :
    minGame u {i} = 0 := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := hz i
    have := minGame_le u {i} j
    simpa [hj] using this
  · rw [le_minGame_iff]; intro j; simpa using hnn j i

/-- Core allocations of a game with nonnegative generators are nonnegative. -/
lemma core_nonneg (hnn : ∀ j i, 0 ≤ u j i) {y : ι → ℚ} (hy : y ∈ core (minGame u))
    (i : ι) : 0 ≤ y i := by
  have := core_ge u hy {i} 0 (fun j => by simpa using hnn j i)
  simpa using this

/-- Every convex combination of generators with a common total lies in the core. -/
lemma comb_mem_core {T : ℚ} (hT : ∀ j, ∑ i, u j i = T) (lam : Fin (k + 1) → ℚ)
    (hl : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    (fun i => ∑ j, lam j * u j i) ∈ core (minGame u) := by
  refine ⟨?_, fun S => ?_⟩
  · rw [minGame_univ u hT, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hT, ← Finset.sum_mul, hs, one_mul]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc minGame u S = ∑ j, lam j * minGame u S := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ j, lam j * ∑ i ∈ S, u j i :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (minGame_le u S j) (hl j)

/-- The core is convex. -/
lemma core_convex (v : Finset ι → ℚ) {y y' : ι → ℚ} (hy : y ∈ core v) (hy' : y' ∈ core v)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun i => a * y i + b * y' i) ∈ core v := by
  refine ⟨?_, fun S => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.1, hy'.1]
    linear_combination (v univ) * hab
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hy.2 S) ha
    have h2 := mul_le_mul_of_nonneg_left (hy'.2 S) hb
    have h3 : v S = a * v S + b * v S := by rw [← add_mul, hab, one_mul]
    linarith

end Games

end LexCore

