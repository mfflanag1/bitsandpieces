import GoldbachObstruction.EightRow

namespace GoldbachObstruction.EightRow
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000

/-- An edge of an alternating walk negates the coefficient. -/
inductive AltWalk (c : ℕ → ℝ) : ℕ → ℕ → ℕ → Prop
  | nil (x) : AltWalk c x x 0
  | step {x y z k} : AltWalk c x y k → c z = -c y → AltWalk c x z (k+1)

theorem walk_value {c : ℕ → ℝ} {x y k : ℕ} (w : AltWalk c x y k) :
    c y = (-1 : ℝ)^k * c x := by
  induction w with
  | nil => simp
  | step w e ih => rw [e, ih, pow_succ]; ring

theorem odd_walk_zero {c : ℕ → ℝ} {x k : ℕ} (w : AltWalk c x x k) (hk : Odd k) :
    c x = 0 := by
  have h := walk_value w
  rw [hk.neg_one_pow, neg_one_mul] at h
  linarith

private theorem checked_divisors {B t : ℕ} {ds : List ℕ}
    (h : (List.range B).all (fun d => t % d != 0 || ds.contains d) = true) :
    ∀ d < B, d ∣ t → d ∈ ds.toFinset := by
  intro d hd hdt
  have hh := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  simpa [Nat.mod_eq_zero_of_dvd hdt] using hh

def graphRows8388608 : List ℕ := [2099959, 2105599, 2097439, 2503297, 3211099, 2153191, 2149051, 2215951, 3248887, 3970069, 3725329, 3387217]

private theorem row8388608_0 (c : ℕ → ℝ) : K 8388608 c 2099959 = c 1 + c 17 := by
  rw [K, smallDivs_eq {1, 17} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17]) (B := 2897) (t := 2099959) (by decide +kernel))]
  rw [sum_insert (by decide), sum_singleton]

private theorem row8388608_1 (c : ℕ → ℝ) : K 8388608 c 2105599 = c 1 + c 19 := by
  rw [K, smallDivs_eq {1, 19} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 19]) (B := 2897) (t := 2105599) (by decide +kernel))]
  rw [sum_insert (by decide), sum_singleton]

private theorem row8388608_2 (c : ℕ → ℝ) : K 8388608 c 2097439 = c 1 + c 23 := by
  rw [K, smallDivs_eq {1, 23} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 23]) (B := 2897) (t := 2097439) (by decide +kernel))]
  rw [sum_insert (by decide), sum_singleton]

private theorem row8388608_3 (c : ℕ → ℝ) : K 8388608 c 2503297 = c 1 + c 23 + c 127 + c 857 := by
  rw [K, smallDivs_eq {1, 23, 127, 857} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 23, 127, 857]) (B := 2897) (t := 2503297) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_4 (c : ℕ → ℝ) : K 8388608 c 3211099 = c 1 + c 23 + c 149 + c 937 := by
  rw [K, smallDivs_eq {1, 23, 149, 937} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 23, 149, 937]) (B := 2897) (t := 3211099) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_5 (c : ℕ → ℝ) : K 8388608 c 2153191 = c 1 + c 23 + c 179 + c 523 := by
  rw [K, smallDivs_eq {1, 23, 179, 523} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 23, 179, 523]) (B := 2897) (t := 2153191) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_6 (c : ℕ → ℝ) : K 8388608 c 2149051 = c 1 + c 23 + c 223 + c 419 := by
  rw [K, smallDivs_eq {1, 23, 223, 419} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 23, 223, 419]) (B := 2897) (t := 2149051) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_7 (c : ℕ → ℝ) : K 8388608 c 2215951 = c 1 + c 19 + c 223 + c 523 := by
  rw [K, smallDivs_eq {1, 19, 223, 523} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 19, 223, 523]) (B := 2897) (t := 2215951) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_8 (c : ℕ → ℝ) : K 8388608 c 3248887 = c 1 + c 17 + c 223 + c 857 := by
  rw [K, smallDivs_eq {1, 17, 223, 857} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17, 223, 857]) (B := 2897) (t := 3248887) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_9 (c : ℕ → ℝ) : K 8388608 c 3970069 = c 1 + c 19 + c 223 + c 937 := by
  rw [K, smallDivs_eq {1, 19, 223, 937} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 19, 223, 937]) (B := 2897) (t := 3970069) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_10 (c : ℕ → ℝ) : K 8388608 c 3725329 = c 1 + c 17 + c 419 + c 523 := by
  rw [K, smallDivs_eq {1, 17, 419, 523} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17, 419, 523]) (B := 2897) (t := 3725329) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row8388608_11 (c : ℕ → ℝ) : K 8388608 c 3387217 = c 1 + c 127 + c 149 + c 179 := by
  rw [K, smallDivs_eq {1, 127, 149, 179} 2897 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 127, 149, 179]) (B := 2897) (t := 3387217) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

theorem graph_actual8388608 : ∀ t ∈ graphRows8388608, 8388608 ≤ 4*t ∧ 2*t ≤ 8388608 ∧ Nat.Prime (8388608-t) := by
  intro t ht
  simp only [graphRows8388608, List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem graph_classes8388608 : IsB 8388608 2099959 17 123527 ∧
    IsB 8388608 2105599 19 110821 ∧
    IsB 8388608 2097439 23 91193 ∧
    IsA3 8388608 2503297 23 127 857 ∧
    IsA3 8388608 3211099 23 149 937 ∧
    IsA3 8388608 2153191 23 179 523 ∧
    IsA3 8388608 2149051 23 223 419 ∧
    IsA3 8388608 2215951 19 223 523 ∧
    IsA3 8388608 3248887 17 223 857 ∧
    IsA3 8388608 3970069 19 223 937 ∧
    IsA3 8388608 3725329 17 419 523 ∧
    IsH 8388608 3387217 127 149 179 := by
  have band17 : InBand 8388608 17 := inBand_of (by norm_num) (by norm_num)
  have band19 : InBand 8388608 19 := inBand_of (by norm_num) (by norm_num)
  have band23 : InBand 8388608 23 := inBand_of (by norm_num) (by norm_num)
  have mark127 : Marked 8388608 127 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark149 : Marked 8388608 149 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark179 : Marked 8388608 179 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark223 : Marked 8388608 223 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark419 : Marked 8388608 419 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark523 : Marked 8388608 523 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark857 : Marked 8388608 857 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark937 : Marked 8388608 937 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have sq123527 : Real.sqrt 8388608 < (123527 : ℕ) := sqrt_lt_of (by norm_num)
  have sq110821 : Real.sqrt 8388608 < (110821 : ℕ) := sqrt_lt_of (by norm_num)
  have sq91193 : Real.sqrt 8388608 < (91193 : ℕ) := sqrt_lt_of (by norm_num)
  unfold IsB IsA3 IsH
  repeat' first | assumption | apply And.intro
  all_goals norm_num

theorem graph_obstruction8388608 (c : ℕ → ℝ) (h1 : c 1 = 1) :
    ∃ t ∈ graphRows8388608, K 8388608 c t ≠ 0 := by
  by_contra! h
  have v0 := h 2099959 (by decide)
  rw [row8388608_0] at v0
  have v1 := h 2105599 (by decide)
  rw [row8388608_1] at v1
  have v2 := h 2097439 (by decide)
  rw [row8388608_2] at v2
  have v3 := h 2503297 (by decide)
  rw [row8388608_3] at v3
  have v4 := h 3211099 (by decide)
  rw [row8388608_4] at v4
  have v5 := h 2153191 (by decide)
  rw [row8388608_5] at v5
  have v6 := h 2149051 (by decide)
  rw [row8388608_6] at v6
  have v7 := h 2215951 (by decide)
  rw [row8388608_7] at v7
  have v8 := h 3248887 (by decide)
  rw [row8388608_8] at v8
  have v9 := h 3970069 (by decide)
  rw [row8388608_9] at v9
  have v10 := h 3725329 (by decide)
  rw [row8388608_10] at v10
  have v11 := h 3387217 (by decide)
  rw [row8388608_11] at v11
  have zero127 : c 127 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 127) (z := 857) (by linarith only [v2, v3])) (z := 223) (by linarith only [v0, v8])) (z := 419) (by linarith only [v2, v6])) (z := 523) (by linarith only [v0, v10])) (z := 223) (by linarith only [v1, v7])) (z := 857) (by linarith only [v0, v8])) (z := 127) (by linarith only [v2, v3])) (by decide)
  have zero149 : c 149 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 149) (z := 937) (by linarith only [v2, v4])) (z := 223) (by linarith only [v1, v9])) (z := 419) (by linarith only [v2, v6])) (z := 523) (by linarith only [v0, v10])) (z := 223) (by linarith only [v1, v7])) (z := 937) (by linarith only [v1, v9])) (z := 149) (by linarith only [v2, v4])) (by decide)
  have zero179 : c 179 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 179) (z := 523) (by linarith only [v2, v5])) (z := 223) (by linarith only [v1, v7])) (z := 419) (by linarith only [v2, v6])) (z := 523) (by linarith only [v0, v10])) (z := 179) (by linarith only [v2, v5])) (by decide)
  linarith only [h1, v11, zero127, zero149, zero179]

def graphRows16777216 : List ℕ := [4195379, 4201607, 5331563, 5535317, 4292957, 4428329, 7458713, 4363427, 7544753, 7903079, 6902969, 4580789]

private theorem row16777216_0 (c : ℕ → ℝ) : K 16777216 c 4195379 = c 1 + c 17 := by
  rw [K, smallDivs_eq {1, 17} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17]) (B := 4097) (t := 4195379) (by decide +kernel))]
  rw [sum_insert (by decide), sum_singleton]

private theorem row16777216_1 (c : ℕ → ℝ) : K 16777216 c 4201607 = c 1 + c 29 := by
  rw [K, smallDivs_eq {1, 29} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29]) (B := 4097) (t := 4201607) (by decide +kernel))]
  rw [sum_insert (by decide), sum_singleton]

private theorem row16777216_2 (c : ℕ → ℝ) : K 16777216 c 5331563 = c 1 + c 29 + c 157 + c 1171 := by
  rw [K, smallDivs_eq {1, 29, 157, 1171} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 157, 1171]) (B := 4097) (t := 5331563) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_3 (c : ℕ → ℝ) : K 16777216 c 5535317 = c 1 + c 29 + c 163 + c 1171 := by
  rw [K, smallDivs_eq {1, 29, 163, 1171} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 163, 1171]) (B := 4097) (t := 5535317) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_4 (c : ℕ → ℝ) : K 16777216 c 4292957 = c 1 + c 29 + c 179 + c 827 := by
  rw [K, smallDivs_eq {1, 29, 179, 827} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 179, 827]) (B := 4097) (t := 4292957) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_5 (c : ℕ → ℝ) : K 16777216 c 4428329 = c 1 + c 29 + c 311 + c 491 := by
  rw [K, smallDivs_eq {1, 29, 311, 491} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 311, 491]) (B := 4097) (t := 4428329) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_6 (c : ℕ → ℝ) : K 16777216 c 7458713 = c 1 + c 29 + c 311 + c 827 := by
  rw [K, smallDivs_eq {1, 29, 311, 827} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 311, 827]) (B := 4097) (t := 7458713) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_7 (c : ℕ → ℝ) : K 16777216 c 4363427 = c 1 + c 29 + c 379 + c 397 := by
  rw [K, smallDivs_eq {1, 29, 379, 397} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 29, 379, 397]) (B := 4097) (t := 4363427) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_8 (c : ℕ → ℝ) : K 16777216 c 7544753 = c 1 + c 17 + c 379 + c 1171 := by
  rw [K, smallDivs_eq {1, 17, 379, 1171} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17, 379, 1171]) (B := 4097) (t := 7544753) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_9 (c : ℕ → ℝ) : K 16777216 c 7903079 = c 1 + c 17 + c 397 + c 1171 := by
  rw [K, smallDivs_eq {1, 17, 397, 1171} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17, 397, 1171]) (B := 4097) (t := 7903079) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_10 (c : ℕ → ℝ) : K 16777216 c 6902969 = c 1 + c 17 + c 491 + c 827 := by
  rw [K, smallDivs_eq {1, 17, 491, 827} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 17, 491, 827]) (B := 4097) (t := 6902969) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private theorem row16777216_11 (c : ℕ → ℝ) : K 16777216 c 4580789 = c 1 + c 157 + c 163 + c 179 := by
  rw [K, smallDivs_eq {1, 157, 163, 179} 4097 (by norm_num) (by norm_num) (by decide) (by simpa using checked_divisors (ds := [1, 157, 163, 179]) (B := 4097) (t := 4580789) (by decide +kernel))]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

theorem graph_actual16777216 : ∀ t ∈ graphRows16777216, 16777216 ≤ 4*t ∧ 2*t ≤ 16777216 ∧ Nat.Prime (16777216-t) := by
  intro t ht
  simp only [graphRows16777216, List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem graph_classes16777216 : IsB 16777216 4195379 17 246787 ∧
    IsB 16777216 4201607 29 144883 ∧
    IsA3 16777216 5331563 29 157 1171 ∧
    IsA3 16777216 5535317 29 163 1171 ∧
    IsA3 16777216 4292957 29 179 827 ∧
    IsA3 16777216 4428329 29 311 491 ∧
    IsA3 16777216 7458713 29 311 827 ∧
    IsA3 16777216 4363427 29 379 397 ∧
    IsA3 16777216 7544753 17 379 1171 ∧
    IsA3 16777216 7903079 17 397 1171 ∧
    IsA3 16777216 6902969 17 491 827 ∧
    IsH 16777216 4580789 157 163 179 := by
  have band17 : InBand 16777216 17 := inBand_of (by norm_num) (by norm_num)
  have band29 : InBand 16777216 29 := inBand_of (by norm_num) (by norm_num)
  have mark157 : Marked 16777216 157 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark163 : Marked 16777216 163 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark179 : Marked 16777216 179 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark311 : Marked 16777216 311 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark379 : Marked 16777216 379 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark397 : Marked 16777216 397 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark491 : Marked 16777216 491 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark827 : Marked 16777216 827 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have mark1171 : Marked 16777216 1171 := marked_of (by norm_num) (by norm_num) (by norm_num)
  have sq246787 : Real.sqrt 16777216 < (246787 : ℕ) := sqrt_lt_of (by norm_num)
  have sq144883 : Real.sqrt 16777216 < (144883 : ℕ) := sqrt_lt_of (by norm_num)
  unfold IsB IsA3 IsH
  repeat' first | assumption | apply And.intro
  all_goals norm_num

theorem graph_obstruction16777216 (c : ℕ → ℝ) (h1 : c 1 = 1) :
    ∃ t ∈ graphRows16777216, K 16777216 c t ≠ 0 := by
  by_contra! h
  have v0 := h 4195379 (by decide)
  rw [row16777216_0] at v0
  have v1 := h 4201607 (by decide)
  rw [row16777216_1] at v1
  have v2 := h 5331563 (by decide)
  rw [row16777216_2] at v2
  have v3 := h 5535317 (by decide)
  rw [row16777216_3] at v3
  have v4 := h 4292957 (by decide)
  rw [row16777216_4] at v4
  have v5 := h 4428329 (by decide)
  rw [row16777216_5] at v5
  have v6 := h 7458713 (by decide)
  rw [row16777216_6] at v6
  have v7 := h 4363427 (by decide)
  rw [row16777216_7] at v7
  have v8 := h 7544753 (by decide)
  rw [row16777216_8] at v8
  have v9 := h 7903079 (by decide)
  rw [row16777216_9] at v9
  have v10 := h 6902969 (by decide)
  rw [row16777216_10] at v10
  have v11 := h 4580789 (by decide)
  rw [row16777216_11] at v11
  have zero157 : c 157 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 157) (z := 1171) (by linarith only [v1, v2])) (z := 379) (by linarith only [v0, v8])) (z := 397) (by linarith only [v1, v7])) (z := 1171) (by linarith only [v0, v9])) (z := 157) (by linarith only [v1, v2])) (by decide)
  have zero163 : c 163 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 163) (z := 1171) (by linarith only [v1, v3])) (z := 379) (by linarith only [v0, v8])) (z := 397) (by linarith only [v1, v7])) (z := 1171) (by linarith only [v0, v9])) (z := 163) (by linarith only [v1, v3])) (by decide)
  have zero179 : c 179 = 0 := odd_walk_zero (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.step (AltWalk.nil (c := c) 179) (z := 827) (by linarith only [v1, v4])) (z := 311) (by linarith only [v1, v6])) (z := 491) (by linarith only [v1, v5])) (z := 827) (by linarith only [v0, v10])) (z := 179) (by linarith only [v1, v4])) (by decide)
  linarith only [h1, v11, zero157, zero163, zero179]

end GoldbachObstruction.EightRow
