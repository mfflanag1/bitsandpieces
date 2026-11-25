import Mathlib

/-!
# The wheel construction for every even `n ≥ 516`: the counting core

Source: `campaigns/prime-first-lower-2026-11-19/model/ROUGH_UNIFORM.md`, section
"An explicit construction from n=516 onward", and `model/check.py` (`check_wheel`).

Let `O` be the `n/2` odd integers in `[1, n)`, `B ⊆ O` the composites divisible by at least one
of `3, 5, 7`, and `R = O \ B`.  Ordered rows are the `x ∈ O` (paired with `n - x ∈ O`).
`bb n` and `rr n` count the ordered rows with both ends in `B`, respectively in `R`.

* `bb_sub_rr`: `bb - rr = n/2 - 2|R| = F(n)` for even `n`;
* `F_add_210`: `F(n + 210) = F(n) + 9` for `n ≥ 8`;
* `F_ge_15`: `F(n) ≥ 15` for every even `n ≥ 516`, with equality at `n = 530`;
* `primePairs_add_seven_le`: the number of unordered prime pairs `p + q = n`
  (diagonal counted once) plus `7` is at most the number of off-diagonal unordered `BB` orbits.
-/

namespace GoldbachObstruction.Wheel

open Finset

/-- `x` is an odd composite divisible by at least one of `3, 5, 7`. -/
def InB (x : ℕ) : Prop := x % 2 = 1 ∧ 1 < x ∧ ¬ x.Prime ∧ (3 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x)

instance : DecidablePred InB := fun x => by unfold InB; infer_instance

/-- The odd integers in `[1, n)`. -/
def odds (n : ℕ) : Finset ℕ := (range n).filter (fun x => x % 2 = 1)

/-- `R = O \ B`. -/
def Rset (n : ℕ) : Finset ℕ := (odds n).filter (fun x => ¬ InB x)

/-- Ordered `BB` rows. -/
def bb (n : ℕ) : ℕ := ((odds n).filter (fun x => InB x ∧ InB (n - x))).card

/-- Ordered `RR` rows. -/
def rr (n : ℕ) : ℕ := ((odds n).filter (fun x => ¬ InB x ∧ ¬ InB (n - x))).card

/-- `F(n) = n/2 - 2|R|`. -/
def F (n : ℕ) : ℤ := ((n / 2 : ℕ) : ℤ) - 2 * ((Rset n).card : ℤ)

/-- Unordered prime pairs `{p, n - p}`, `p ≤ n - p`, the diagonal counted once. -/
def primePairs (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun p => 2 * p ≤ n ∧ p.Prime ∧ (n - p).Prime)).card

/-- Off-diagonal unordered `BB` orbits `{x, n - x}`, `x < n - x`. -/
def bbOrbits (n : ℕ) : ℕ := ((range n).filter (fun x => 2 * x < n ∧ InB x ∧ InB (n - x))).card

/-! ### `|O| = n/2` and the row identity -/

lemma card_odds (n : ℕ) : (odds n).card = n / 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [odds, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ← odds, ih]; omega
    · rw [← odds, ih]; omega

lemma sum_reflect {n : ℕ} (hn : n % 2 = 0) (g : ℕ → ℤ) :
    ∑ x ∈ odds n, g (n - x) = ∑ x ∈ odds n, g x := by
  refine Finset.sum_nbij' (fun x => n - x) (fun x => n - x) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [odds, mem_filter, mem_range] at hx ⊢; omega
  · intro x hx; simp only [odds, mem_filter, mem_range] at hx ⊢; omega
  · intro x hx; simp only [odds, mem_filter, mem_range] at hx; omega
  · intro x hx; simp only [odds, mem_filter, mem_range] at hx; omega
  · intro x hx; rfl

/-- **Row identity.** `bb - rr = |O| - 2|R| = F(n)` for even `n`. -/
theorem bb_sub_rr {n : ℕ} (hn : n % 2 = 0) : (bb n : ℤ) - rr n = F n := by
  have key : ∀ x ∈ odds n,
      ((if InB x ∧ InB (n - x) then 1 else 0 : ℕ) : ℤ) -
        ((if ¬ InB x ∧ ¬ InB (n - x) then 1 else 0 : ℕ) : ℤ) =
      1 - ((if ¬ InB x then 1 else 0 : ℕ) : ℤ) - ((if ¬ InB (n - x) then 1 else 0 : ℕ) : ℤ) := by
    intro x _
    by_cases h1 : InB x <;> by_cases h2 : InB (n - x) <;> simp [h1, h2]
  have hsum := Finset.sum_congr rfl key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  rw [sum_reflect hn (fun y => ((if ¬ InB y then 1 else 0 : ℕ) : ℤ))] at hsum
  simp only [← Nat.cast_sum, ← Finset.card_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    at hsum
  rw [F, bb, rr, Rset, ← card_odds n]
  linarith

/-! ### `|R| = #{odd x < n, 3 ∤ x, 5 ∤ x, 7 ∤ x} + 3` -/

/-- Odd and coprime to `105`, written with divisibility. -/
def Q (x : ℕ) : Prop := x % 2 = 1 ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x ∧ ¬ 7 ∣ x

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

lemma notInB_iff {x : ℕ} (hx : x % 2 = 1) : ¬ InB x ↔ Q x ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
  unfold InB Q
  constructor
  · intro h
    by_cases h3 : 3 ∣ x
    · by_cases hp : x.Prime
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm)
      · exact absurd ⟨hx, by omega, hp, Or.inl h3⟩ h
    by_cases h5 : 5 ∣ x
    · by_cases hp : x.Prime
      · exact Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).mp h5).symm))
      · exact absurd ⟨hx, by omega, hp, Or.inr (Or.inl h5)⟩ h
    by_cases h7 : 7 ∣ x
    · by_cases hp : x.Prime
      · exact Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp).mp h7).symm))
      · exact absurd ⟨hx, by omega, hp, Or.inr (Or.inr h7)⟩ h
    exact Or.inl ⟨hx, h3, h5, h7⟩
  · rintro (⟨_, h3, h5, h7⟩ | rfl | rfl | rfl)
    · rintro ⟨_, _, _, h⟩; tauto
    · rintro ⟨_, _, h, _⟩; exact h Nat.prime_three
    · rintro ⟨_, _, h, _⟩; exact h (by norm_num)
    · rintro ⟨_, _, h, _⟩; exact h (by norm_num)

theorem card_Rset {n : ℕ} (hn : 8 ≤ n) : (Rset n).card = Nat.count Q n + 3 := by
  have : Rset n = ((range n).filter Q) ∪ {3, 5, 7} := by
    ext x
    simp only [Rset, odds, mem_filter, mem_range, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases (notInB_iff h2).mp h3 with h | h | h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (⟨h1, h⟩ | h | h | h)
      · exact ⟨⟨h1, h.1⟩, (notInB_iff h.1).mpr (Or.inl h)⟩
      all_goals subst h; exact ⟨⟨by omega, by norm_num⟩, (notInB_iff (by norm_num)).mpr (by simp)⟩
  rw [this, card_union_of_disjoint, Nat.count_eq_card_filter_range]
  · rfl
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, Q, mem_insert, mem_singleton] at hx hx'
    rcases hx' with rfl | rfl | rfl <;> simp_all

/-! ### Periodicity -/

set_option maxRecDepth 100000 in
theorem count_add_210 (n : ℕ) : Nat.count Q (n + 210) = Nat.count Q n + 48 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 210 = (m + 210) + 1 by omega, Nat.count_succ Q (m + 210),
      Nat.count_succ Q m, ih]
    have : Q (m + 210) ↔ Q m := by unfold Q; omega
    simp only [this]
    omega

theorem F_eq {n : ℕ} (hn : 8 ≤ n) : F n = ((n / 2 : ℕ) : ℤ) - 2 * ((Nat.count Q n : ℤ) + 3) := by
  rw [F, card_Rset hn]; push_cast; ring

/-- **Periodicity.** `F(n + 210) = F(n) + 9`. -/
theorem F_add_210 {n : ℕ} (hn : 8 ≤ n) : F (n + 210) = F n + 9 := by
  rw [F_eq hn, F_eq (by omega), count_add_210, show (n + 210) / 2 = n / 2 + 105 by omega]
  push_cast; ring

/-! ### One period, checked by the kernel -/

/-- The value of `F` through the decidable count. -/
def F' (n : ℕ) : ℤ := ((n / 2 : ℕ) : ℤ) - 2 * ((Nat.count Q n : ℤ) + 3)

set_option maxRecDepth 100000 in
theorem F'_period : ∀ i < 105, 15 ≤ F' (516 + 2 * i) := by decide

set_option maxRecDepth 100000 in
theorem F_530 : F 530 = 15 := by
  rw [F_eq (by norm_num)]; decide

/-- **`F(n) ≥ 15` for every even `n ≥ 516`.** -/
theorem F_ge_15 : ∀ n, 516 ≤ n → n % 2 = 0 → 15 ≤ F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h2
    by_cases h : n < 726
    · have := F'_period ((n - 516) / 2) (by omega)
      rw [show 516 + 2 * ((n - 516) / 2) = n by omega] at this
      rw [F_eq (by omega)]; exact this
    · have := ih (n - 210) (by omega) (by omega) (by omega)
      rw [show n = (n - 210) + 210 by omega, F_add_210 (by omega)]
      linarith

/-! ### Orbits and the matching inequality -/

/-- For a reflection-symmetric `g`, the sum over `[0, n]` is twice the sum over `2x < n`, plus
the diagonal. -/
lemma sum_orbits {n : ℕ} (hn : n % 2 = 0) (g : ℕ → ℕ) (hg : ∀ x ≤ n, g (n - x) = g x) :
    ∑ x ∈ range (n + 1), g x =
      2 * ∑ x ∈ (range (n + 1)).filter (fun x => 2 * x < n), g x + g (n / 2) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => 2 * x < n),
    ← Finset.sum_filter_add_sum_filter_not ((range (n + 1)).filter (fun x => ¬ 2 * x < n))
      (fun x => 2 * x = n)]
  have hdiag : ((range (n + 1)).filter (fun x => ¬ 2 * x < n)).filter (fun x => 2 * x = n) =
      {n / 2} := by
    ext x; simp only [mem_filter, mem_range, mem_singleton]; omega
  have href : ∑ x ∈ ((range (n + 1)).filter (fun x => ¬ 2 * x < n)).filter
      (fun x => ¬ 2 * x = n), g x = ∑ x ∈ (range (n + 1)).filter (fun x => 2 * x < n), g x := by
    refine Finset.sum_nbij' (fun x => n - x) (fun x => n - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx; omega
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      exact (hg x (by omega)).symm
  rw [hdiag, href, sum_singleton]
  ring

/-- Both ends of the row `{x, n - x}` prime. -/
def PP (n x : ℕ) : Prop := x.Prime ∧ (n - x).Prime

/-- Both ends of the row `{x, n - x}` in `B`. -/
def QQ (n x : ℕ) : Prop := InB x ∧ InB (n - x)

instance (n : ℕ) : DecidablePred (PP n) := fun x => by unfold PP; infer_instance
instance (n : ℕ) : DecidablePred (QQ n) := fun x => by unfold QQ; infer_instance

lemma PP_symm {n : ℕ} : ∀ x ≤ n, PP n (n - x) ↔ PP n x := by
  intro x hx; unfold PP; rw [show n - (n - x) = x by omega]; exact and_comm

lemma QQ_symm {n : ℕ} : ∀ x ≤ n, QQ n (n - x) ↔ QQ n x := by
  intro x hx; unfold QQ; rw [show n - (n - x) = x by omega]; exact and_comm

lemma orbit_card {n : ℕ} (hn : n % 2 = 0) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ x ≤ n, p (n - x) ↔ p x) :
    ((range (n + 1)).filter p).card =
      2 * ((range (n + 1)).filter (fun x => 2 * x < n ∧ p x)).card +
        (if p (n / 2) then 1 else 0) := by
  have := sum_orbits hn (fun x => if p x then 1 else 0) (fun x hx => by simp only [hp x hx])
  simpa only [← Finset.card_filter, Finset.filter_filter] using this

lemma primePairs_le (n : ℕ) :
    primePairs n ≤ ((range (n + 1)).filter (fun x => 2 * x < n ∧ PP n x)).card +
      (if PP n (n / 2) then 1 else 0) := by
  unfold primePairs
  split_ifs with h
  · calc _ ≤ ((range (n + 1)).filter (fun x => 2 * x < n ∧ PP n x) ∪ {n / 2}).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, mem_range, mem_union, mem_singleton] at hx ⊢
          by_cases h' : 2 * x < n
          · exact Or.inl ⟨hx.1, h', hx.2.2⟩
          · exact Or.inr (by omega)
      _ ≤ _ := by rw [← card_singleton (n / 2)]; exact card_union_le _ _
  · rw [add_zero]
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    by_cases h' : 2 * x < n
    · exact ⟨hx.1, h', hx.2.2⟩
    · exfalso
      rw [show x = n / 2 by omega] at hx
      exact h hx.2.2

/-- **Matching inequality.** For every even `n ≥ 516`, the unordered prime pairs at `n` (the
diagonal counted once) number at least `7` fewer than the off-diagonal unordered `BB` orbits. -/
theorem primePairs_add_seven_le {n : ℕ} (h1 : 516 ≤ n) (h2 : n % 2 = 0) :
    primePairs n + 7 ≤ bbOrbits n := by
  have opp := orbit_card h2 (PP n) PP_symm
  have oqq := orbit_card h2 (QQ n) QQ_symm
  have hPle := primePairs_le n
  -- ordered prime rows are `RR` rows
  have hPR : ((range (n + 1)).filter (PP n)).card ≤ rr n := by
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_range, PP] at hx
    obtain ⟨hx1, hp, hq⟩ := hx
    have hx2 : x < n := by
      by_contra h
      rw [show n - x = 0 by omega] at hq
      exact Nat.not_prime_zero hq
    have hodd : x % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · rw [h] at hq
        rcases hq.eq_two_or_odd with h' | h' <;> omega
      · exact h
    simp only [odds, mem_filter, mem_range]
    exact ⟨⟨hx2, hodd⟩, fun h => h.2.2.1 hp, fun h => h.2.2.1 hq⟩
  -- ordered `BB` rows
  have hBB : ((range (n + 1)).filter (QQ n)).card = bb n := by
    rw [bb]
    congr 1
    ext x
    simp only [mem_filter, mem_range, odds, QQ]
    constructor
    · rintro ⟨_, hb1, hb2⟩
      exact ⟨⟨by have := hb2.2.1; omega, hb1.1⟩, hb1, hb2⟩
    · rintro ⟨⟨h1, _⟩, hb⟩
      exact ⟨by omega, hb⟩
  have hO : ((range (n + 1)).filter (fun x => 2 * x < n ∧ QQ n x)).card ≤ bbOrbits n := by
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, hx.2.1, hx.2.2⟩
  have hF := F_ge_15 n h1 h2
  rw [← bb_sub_rr h2] at hF
  have hd1 : (if PP n (n / 2) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hd2 : (if QQ n (n / 2) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega


end GoldbachObstruction.Wheel
