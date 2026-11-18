import Mathlib

/-!
# Theorem A of the five-player selector note: padded Housman–Clark games

For every `n ≥ 4`, players `Fin n`; the four "real" players are indices `0,1,2,3`
(paper players `1,2,3,4`), and the others are null players `Z`.

`h` is the four-player game printed by Housman and Clark (1998):
`h(i)=0`, `h(12)=h(34)=0`, cross pairs `1`, triples `1`, `h(1234)=2`.
The base game is `v(S) = h(S ∩ {1,2,3,4})`, and `w_l = v + 1_{R_l}` raises the worth of
`R_l = N ∖ {l}` by one.

We prove:
* `v` is exact;
* `w_2` and `w_4` are totally balanced and not exact;
* (the impossibility) there are no core points `x ∈ C(v)`, `y ∈ C(w_2)`, `z ∈ C(w_4)` with
  `x_1 ≤ y_1` (player 1 lies in `R_2`) and `x_3 ≤ z_3` (player 3 lies in `R_4`).  Hence no
  class of games containing `v, w_2, w_4` (in particular the totally balanced games on `n`
  players) has a one-coalition monotone core selection.
-/

namespace PaddingHC

open Finset

variable {n : ℕ}

/-- Core of a game on `Fin n`. -/
def Core (w : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i, x i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, x i}

/-- Exactness: every coalition is tight at some core point. -/
def Exact (w : Finset (Fin n) → ℝ) : Prop :=
  ∀ T : Finset (Fin n), ∃ x ∈ Core w, ∑ i ∈ T, x i = w T

/-- Total balancedness: every subgame `w|_U` (`U` nonempty) has a nonempty core. -/
def TotallyBalanced (w : Finset (Fin n) → ℝ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty →
    ∃ x : Fin n → ℝ, ∑ i ∈ U, x i = w U ∧ ∀ T ⊆ U, w T ≤ ∑ i ∈ T, x i

/-- Housman–Clark's four-player game as a function of the four membership bits. -/
def h (b0 b1 b2 b3 : Bool) : ℝ :=
  match b0, b1, b2, b3 with
  | true, true, true, true => 2
  | true, true, true, false => 1
  | true, true, false, true => 1
  | true, false, true, true => 1
  | false, true, true, true => 1
  | true, false, true, false => 1
  | true, false, false, true => 1
  | false, true, true, false => 1
  | false, true, false, true => 1
  | _, _, _, _ => 0

section Game

/-- The four real players. -/
def p (hn : 4 ≤ n) (k : ℕ) (hk : k < 4) : Fin n := ⟨k, by omega⟩

/-- Base game `v(S) = h(S ∩ {1,2,3,4})`. -/
noncomputable def v (hn : 4 ≤ n) (S : Finset (Fin n)) : ℝ :=
  h (decide (p hn 0 (by norm_num) ∈ S)) (decide (p hn 1 (by norm_num) ∈ S))
    (decide (p hn 2 (by norm_num) ∈ S)) (decide (p hn 3 (by norm_num) ∈ S))

/-- `R_l = N ∖ {l}`. -/
def R (hn : 4 ≤ n) (l : ℕ) (hl : l < 4) : Finset (Fin n) := univ.erase (p hn l hl)

/-- `w_l = v + 1_{R_l}`. -/
noncomputable def w (hn : 4 ≤ n) (l : ℕ) (hl : l < 4) (S : Finset (Fin n)) : ℝ :=
  v hn S + if S = R hn l hl then 1 else 0

/-- The segment points `x_a = (a, a, 1-a, 1-a, 0, …, 0)`. -/
noncomputable def seg (hn : 4 ≤ n) (a : ℝ) : Fin n → ℝ := fun i =>
  (if i = p hn 0 (by norm_num) then a else 0) + (if i = p hn 1 (by norm_num) then a else 0)
  + (if i = p hn 2 (by norm_num) then 1 - a else 0)
  + (if i = p hn 3 (by norm_num) then 1 - a else 0)

end Game

section Proofs

variable {hn : 4 ≤ n}

lemma p_ne {k l : ℕ} {hk : k < 4} {hl : l < 4} (h : k ≠ l) : p hn k hk ≠ p hn l hl := by
  intro e; apply h; simpa [p] using congrArg Fin.val e

lemma sum_seg (a : ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S, seg hn a i =
      (if p hn 0 (by norm_num) ∈ S then a else 0) + (if p hn 1 (by norm_num) ∈ S then a else 0)
      + (if p hn 2 (by norm_num) ∈ S then 1 - a else 0)
      + (if p hn 3 (by norm_num) ∈ S then 1 - a else 0) := by
  simp only [seg, Finset.sum_add_distrib, Finset.sum_ite_eq']

lemma v_univ : v hn univ = 2 := by simp [v, h]

lemma seg_mem_core {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : seg hn a ∈ Core (v hn) := by
  refine ⟨?_, fun T => ?_⟩
  · rw [sum_seg, v_univ]; simp; ring
  · rw [sum_seg]
    simp only [v]
    by_cases h0 : p hn 0 (by norm_num) ∈ T <;> by_cases h1 : p hn 1 (by norm_num) ∈ T <;>
      by_cases h2 : p hn 2 (by norm_num) ∈ T <;> by_cases h3 : p hn 3 (by norm_num) ∈ T <;>
      simp [h0, h1, h2, h3, h] <;> linarith

/-- **`v` is exact**, with tight points `x_0` or `x_1`. -/
theorem v_exact : Exact (v hn) := by
  intro T
  have c0 := seg_mem_core (hn := hn) (a := 0) le_rfl zero_le_one
  have c1 := seg_mem_core (hn := hn) (a := 1) zero_le_one le_rfl
  by_cases h0 : p hn 0 (by norm_num) ∈ T <;> by_cases h1 : p hn 1 (by norm_num) ∈ T <;>
    by_cases h2 : p hn 2 (by norm_num) ∈ T <;> by_cases h3 : p hn 3 (by norm_num) ∈ T
  all_goals first
    | (refine ⟨_, c0, ?_⟩; rw [sum_seg]; simp [v, h0, h1, h2, h3, h] <;> norm_num; done)
    | (refine ⟨_, c1, ?_⟩; rw [sum_seg]; simp [v, h0, h1, h2, h3, h] <;> norm_num; done)

/-- Core points of `w_l` are core points of `v` with `x(R_l) ≥ 2`. -/
lemma core_w {l : ℕ} {hl : l < 4} {y : Fin n → ℝ} (hy : y ∈ Core (w hn l hl)) :
    y ∈ Core (v hn) ∧ 2 ≤ ∑ i ∈ R hn l hl, y i := by
  have hR : R hn l hl ≠ univ := by
    intro e
    have : p hn l hl ∈ R hn l hl := by rw [e]; exact mem_univ _
    simp [R] at this
  have hvR : v hn (R hn l hl) = 1 := by
    interval_cases l <;> simp [v, R, h, Finset.mem_erase, p_ne]
  refine ⟨⟨?_, fun T => ?_⟩, ?_⟩
  · have := hy.1; simp only [w, if_neg hR.symm, add_zero] at this; exact this
  · have := hy.2 T; simp only [w] at this
    split_ifs at this <;> linarith
  · have := hy.2 (R hn l hl); simp only [w, hvR, if_true] at this; linarith

/-- Splitting off one player from a coalition sum. -/
lemma sum_erase' (y : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    ∑ j ∈ S, y j = y i + ∑ j ∈ S.erase i, y j := (add_sum_erase S y hi).symm

/-- Core constraints of `v` used below, at explicit coalitions. -/
lemma v_pair {i j : ℕ} {hi : i < 4} {hj : j < 4} (_hij : i ≠ j) :
    v hn {p hn i hi, p hn j hj} =
      h (decide (0 = i ∨ 0 = j)) (decide (1 = i ∨ 1 = j)) (decide (2 = i ∨ 2 = j))
        (decide (3 = i ∨ 3 = j)) := by
  simp only [v, Finset.mem_insert, Finset.mem_singleton]
  congr 1 <;> simp [p, Fin.ext_iff]

lemma y_facts {y : Fin n → ℝ} (hy : y ∈ Core (w hn 1 (by norm_num))) :
    y (p hn 0 (by norm_num)) ≤ 0 ∧ 1 ≤ y (p hn 2 (by norm_num)) := by
  obtain ⟨hc, hR⟩ := core_w hy
  set q0 := p hn 0 (by norm_num); set q1 := p hn 1 (by norm_num)
  set q2 := p hn 2 (by norm_num); set q3 := p hn 3 (by norm_num)
  have n01 : q0 ≠ q1 := p_ne (by norm_num)
  have n03 : q0 ≠ q3 := p_ne (by norm_num)
  have n12 : q1 ≠ q2 := p_ne (by norm_num)
  have n13 : q1 ≠ q3 := p_ne (by norm_num)
  have n23 : q2 ≠ q3 := p_ne (by norm_num)
  have n02 : q0 ≠ q2 := p_ne (by norm_num)
  -- efficiency and the raise at `R_2 = N ∖ {2}` give `y_2 ≤ 0`
  have eff := hc.1; rw [v_univ] at eff
  rw [sum_erase' y (mem_univ q1)] at eff
  have hy1 : y q1 ≤ 0 := by simp only [R] at hR; linarith
  -- singleton `{2}`
  have s1 := hc.2 {q1}
  have v1 : v hn {q1} = 0 := by simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v1, sum_singleton] at s1
  -- cross pairs `{2,3}` and `{2,4}`
  have c12 := hc.2 {q1, q2}
  have v12 : v hn {q1, q2} = 1 := by
    simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v12, sum_pair n12] at c12
  have c13 := hc.2 {q1, q3}
  have v13 : v hn {q1, q3} = 1 := by
    simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v13, sum_pair n13] at c13
  -- the coalition `N ∖ {1,4} = {2,3} ∪ Z` has worth `1`
  have cT := hc.2 ((univ.erase q0).erase q3)
  have vT : v hn ((univ.erase q0).erase q3) = 1 := by
    simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [vT] at cT
  have e2 := hc.1; rw [v_univ, sum_erase' y (mem_univ q0),
    sum_erase' y (mem_erase.2 ⟨n03.symm, mem_univ q3⟩)] at e2
  constructor <;> linarith

lemma z_facts {z : Fin n → ℝ} (hz : z ∈ Core (w hn 3 (by norm_num))) :
    z (p hn 2 (by norm_num)) ≤ 0 ∧ 1 ≤ z (p hn 0 (by norm_num)) := by
  obtain ⟨hc, hR⟩ := core_w hz
  set q0 := p hn 0 (by norm_num); set q1 := p hn 1 (by norm_num)
  set q2 := p hn 2 (by norm_num); set q3 := p hn 3 (by norm_num)
  have n03 : q0 ≠ q3 := p_ne (by norm_num)
  have n13 : q1 ≠ q3 := p_ne (by norm_num)
  have n12 : q1 ≠ q2 := p_ne (by norm_num)
  have n23 : q2 ≠ q3 := p_ne (by norm_num)
  have eff := hc.1; rw [v_univ] at eff
  rw [sum_erase' z (mem_univ q3)] at eff
  have hz3 : z q3 ≤ 0 := by simp only [R] at hR; linarith
  have s3 := hc.2 {q3}
  have v3 : v hn {q3} = 0 := by simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v3, sum_singleton] at s3
  have c03 := hc.2 {q0, q3}
  have v03 : v hn {q0, q3} = 1 := by simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v03, sum_pair n03] at c03
  have c13 := hc.2 {q1, q3}
  have v13 : v hn {q1, q3} = 1 := by simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [v13, sum_pair n13] at c13
  -- the coalition `N ∖ {2,3} = {1,4} ∪ Z` has worth `1`
  have cT := hc.2 ((univ.erase q2).erase q1)
  have vT : v hn ((univ.erase q2).erase q1) = 1 := by
    simp [v, h, q0, q1, q2, q3, p, Fin.ext_iff]
  rw [vT] at cT
  have e2 := hc.1; rw [v_univ, sum_erase' z (mem_univ q2),
    sum_erase' z (mem_erase.2 ⟨n12, mem_univ q1⟩)] at e2
  constructor <;> linarith

/-- **The impossibility.** No `x ∈ C(v)`, `y ∈ C(w_2)`, `z ∈ C(w_4)` satisfy the two
monotonicity inequalities `x_1 ≤ y_1` (player 1 ∈ R_2) and `x_3 ≤ z_3` (player 3 ∈ R_4). -/
theorem no_monotone_points {x y z : Fin n → ℝ} (hx : x ∈ Core (v hn))
    (hy : y ∈ Core (w hn 1 (by norm_num))) (hz : z ∈ Core (w hn 3 (by norm_num))) :
    ¬ (x (p hn 0 (by norm_num)) ≤ y (p hn 0 (by norm_num)) ∧
        x (p hn 2 (by norm_num)) ≤ z (p hn 2 (by norm_num))) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hy0, -⟩ := y_facts hy
  obtain ⟨hz2, -⟩ := z_facts hz
  have c02 := hx.2 {p hn 0 (by norm_num), p hn 2 (by norm_num)}
  have v02 : v hn {p hn 0 (by norm_num), p hn 2 (by norm_num)} = 1 := by
    simp [v, h, p, Fin.ext_iff]
  rw [v02, sum_pair (p_ne (by norm_num))] at c02
  linarith

/-- The raises are one-coalition raises of `v` at proper coalitions containing the
respective player. -/
theorem raises_are_single :
    (∀ S, S ≠ R hn 1 (by norm_num) → w hn 1 (by norm_num) S = v hn S) ∧
    w hn 1 (by norm_num) (R hn 1 (by norm_num)) = v hn (R hn 1 (by norm_num)) + 1 ∧
    p hn 0 (by norm_num) ∈ R hn 1 (by norm_num) ∧
    (∀ S, S ≠ R hn 3 (by norm_num) → w hn 3 (by norm_num) S = v hn S) ∧
    w hn 3 (by norm_num) (R hn 3 (by norm_num)) = v hn (R hn 3 (by norm_num)) + 1 ∧
    p hn 2 (by norm_num) ∈ R hn 3 (by norm_num) := by
  refine ⟨fun S hS => by simp [w, hS], by simp [w], ?_, fun S hS => by simp [w, hS],
    by simp [w], ?_⟩
  · simp [R, p_ne]
  · simp [R, p_ne]

/-- **No monotone selection.** For any class `D` of games containing `v, w_2, w_4`, no core
selection on `D` is one-coalition monotone along the two raises. -/
theorem no_monotone_selection (D : Set (Finset (Fin n) → ℝ)) (hv : v hn ∈ D)
    (h2 : w hn 1 (by norm_num) ∈ D) (h4 : w hn 3 (by norm_num) ∈ D)
    (σ : (Finset (Fin n) → ℝ) → (Fin n → ℝ)) (hσ : ∀ u ∈ D, σ u ∈ Core u) :
    ¬ ((∀ i ∈ R hn 1 (by norm_num), σ (v hn) i ≤ σ (w hn 1 (by norm_num)) i) ∧
       (∀ i ∈ R hn 3 (by norm_num), σ (v hn) i ≤ σ (w hn 3 (by norm_num)) i)) := by
  rintro ⟨m2, m4⟩
  exact no_monotone_points (hσ _ hv) (hσ _ h2) (hσ _ h4)
    ⟨m2 _ raises_are_single.2.2.1, m4 _ raises_are_single.2.2.2.2.2⟩

/-- `w_2` is not exact: no core point is tight at `{3}`. -/
theorem w2_not_exact : ¬ Exact (w hn 1 (by norm_num)) := by
  intro hE
  obtain ⟨y, hy, ht⟩ := hE {p hn 2 (by norm_num)}
  obtain ⟨-, hy2⟩ := y_facts hy
  have : w hn 1 (by norm_num) {p hn 2 (by norm_num)} = 0 := by
    have hne : ({p hn 2 (by norm_num)} : Finset (Fin n)) ≠ R hn 1 (by norm_num) := by
      intro e
      have : p hn 0 (by norm_num) ∈ ({p hn 2 (by norm_num)} : Finset (Fin n)) := by
        rw [e]; simp [R, p_ne]
      simp [p_ne] at this
    rw [w, if_neg hne]; simp [v, h, p, Fin.ext_iff]
  rw [this, sum_singleton] at ht
  linarith

/-- `w_4` is not exact: no core point is tight at `{1}`. -/
theorem w4_not_exact : ¬ Exact (w hn 3 (by norm_num)) := by
  intro hE
  obtain ⟨z, hz, ht⟩ := hE {p hn 0 (by norm_num)}
  obtain ⟨-, hz0⟩ := z_facts hz
  have : w hn 3 (by norm_num) {p hn 0 (by norm_num)} = 0 := by
    have hne : ({p hn 0 (by norm_num)} : Finset (Fin n)) ≠ R hn 3 (by norm_num) := by
      intro e
      have : p hn 1 (by norm_num) ∈ ({p hn 0 (by norm_num)} : Finset (Fin n)) := by
        rw [e]; simp [R, p_ne]
      simp [p_ne] at this
    rw [w, if_neg hne]; simp [v, h, p, Fin.ext_iff]
  rw [this, sum_singleton] at ht
  linarith

/-- A raised game `w_l` is totally balanced, given a core point `q` of `v` with `q(R_l) = 2`
and `q(N) = 2`. -/
lemma w_tb_of {l : ℕ} {hl : l < 4} (q : Fin n → ℝ) (hq : q ∈ Core (v hn))
    (hqR : ∑ i ∈ R hn l hl, q i = 2) : TotallyBalanced (w hn l hl) := by
  intro U _
  by_cases hU : R hn l hl ⊆ U
  · -- `U = R_l` or `U = N`; use `q`
    refine ⟨q, ?_, fun T _ => ?_⟩
    · by_cases hUR : U = R hn l hl
      · subst hUR; simp [w, hqR]; rw [show v hn (R hn l hl) = 1 by
          interval_cases l <;> simp [v, R, h, Finset.mem_erase, p_ne]]; norm_num
      · have hUu : U = univ := by
          ext i; simp only [mem_univ, iff_true]
          by_contra hi
          apply hUR
          apply le_antisymm _ hU
          intro j hj
          simp only [R, mem_erase, mem_univ, and_true]
          rintro rfl
          have : i ∈ R hn l hl := by
            simp only [R, mem_erase, mem_univ, and_true]
            rintro rfl; exact hi hj
          exact hi (hU this)
        subst hUu
        have hR : (univ : Finset (Fin n)) ≠ R hn l hl := by
          intro e
          have : p hn l hl ∈ R hn l hl := by rw [← e]; exact mem_univ _
          simp [R] at this
        simp only [w, if_neg hR, add_zero]; exact hq.1
    · simp only [w]
      split_ifs with hT
      · subst hT; rw [hqR]; rw [show v hn (R hn l hl) = 1 by
          interval_cases l <;> simp [v, R, h, Finset.mem_erase, p_ne]]; norm_num
      · simpa using hq.2 T
  · -- `w_l` agrees with `v` on subsets of `U`; use a core point of `v` tight at `U`
    obtain ⟨x, hx, hxU⟩ := v_exact (hn := hn) U
    have hne : ∀ T ⊆ U, T ≠ R hn l hl := fun T hT e => hU (e ▸ hT)
    refine ⟨x, ?_, fun T hT => ?_⟩
    · simp only [w, if_neg (hne U subset_rfl), add_zero]; exact hxU
    · simp only [w, if_neg (hne T hT), add_zero]; exact hx.2 T

theorem w2_tb : TotallyBalanced (w hn 1 (by norm_num)) := by
  refine w_tb_of (seg hn 0) (seg_mem_core le_rfl zero_le_one) ?_
  rw [sum_seg]; simp [R, p_ne]; norm_num

theorem w4_tb : TotallyBalanced (w hn 3 (by norm_num)) := by
  refine w_tb_of (seg hn 1) (seg_mem_core zero_le_one le_rfl) ?_
  rw [sum_seg]; simp [R, p_ne]; norm_num

/-- **Theorem A (packaged).** For every `n ≥ 4`: `v` is exact, `w_2, w_4` are totally
balanced and not exact, and no core selection on any class containing `v, w_2, w_4`
(e.g. all totally balanced games on `Fin n`) is one-coalition monotone. -/
theorem theoremA :
    Exact (v hn) ∧ TotallyBalanced (w hn 1 (by norm_num)) ∧
      TotallyBalanced (w hn 3 (by norm_num)) ∧ ¬ Exact (w hn 1 (by norm_num)) ∧
      ¬ Exact (w hn 3 (by norm_num)) ∧
      ∀ (D : Set (Finset (Fin n) → ℝ)), v hn ∈ D → w hn 1 (by norm_num) ∈ D →
        w hn 3 (by norm_num) ∈ D →
        ∀ σ : (Finset (Fin n) → ℝ) → (Fin n → ℝ), (∀ u ∈ D, σ u ∈ Core u) →
          ¬ ((∀ i ∈ R hn 1 (by norm_num), σ (v hn) i ≤ σ (w hn 1 (by norm_num)) i) ∧
             (∀ i ∈ R hn 3 (by norm_num), σ (v hn) i ≤ σ (w hn 3 (by norm_num)) i)) :=
  ⟨v_exact, w2_tb, w4_tb, w2_not_exact, w4_not_exact,
    fun D hv h2 h4 σ hσ => no_monotone_selection D hv h2 h4 σ hσ⟩

end Proofs

end PaddingHC
