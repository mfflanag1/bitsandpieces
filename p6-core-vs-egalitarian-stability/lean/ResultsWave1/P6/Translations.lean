import ResultsWave1.P6.Game

/-!
# Section 5: additive translations (Corollary 2, the remark after it, Proposition 3)
-/

namespace P6

open Finset

/-- `U = (0,1,0,1,2,0)`, `V = (1,0,1,0,0,2)`. -/
def Uq : Fin 6 → ℚ := ![0, 1, 0, 1, 2, 0]
def Vq : Fin 6 → ℚ := ![1, 0, 1, 0, 0, 2]
/-- The game `w = min(U, V)` (Shellshear–Sudhölter's game up to relabelling). -/
def wq (S : Finset (Fin 6)) : ℚ := min (∑ i ∈ S, Uq i) (∑ i ∈ S, Vq i)
def w : Finset (Fin 6) → ℝ := gen2 (fun i => (Uq i : ℝ)) (fun i => (Vq i : ℝ))
/-- `c = (1,0,0,0,1,0)`. -/
def cvec : Fin 6 → ℝ := ![1, 0, 0, 0, 1, 0]

lemma w_eq_cast : w = castGame wq := by
  funext S; simp [w, gen2, castGame, wq, xs]

/-- `v = w + c`. -/
theorem v_eq_translate_w : v = translate w cvec := by
  funext S
  simp only [v, w, gen2, translate, xs, Ar, Br]
  have hA : ∀ i, ((Aq i : ℚ) : ℝ) = (Uq i : ℝ) + cvec i := by
    intro i; fin_cases i <;> norm_num [Aq, Uq, cvec]
  have hB : ∀ i, ((Bq i : ℚ) : ℝ) = (Vq i : ℝ) + cvec i := by
    intro i; fin_cases i <;> norm_num [Bq, Vq, cvec]
  simp only [hA, hB, sum_add_distrib]
  exact min_add_add_right _ _ _

theorem w_eq_translate_v : w = translate v (-cvec) := by
  funext S; rw [v_eq_translate_w]; simp [translate, xs, sum_neg_distrib]

set_option maxRecDepth 100000

/-- Proof of Corollary 2: round 1 of `w` fixes players 5, 6 at `1` through `{5,6}`, round 2
fixes the others at `1/2` and admits `N`; the claims are `(1/2,1/2,1/2,1/2,1,1)`. -/
theorem w_trace : admColl wq 1 = {{4, 5}} ∧ (round wq 1).P = {4, 5} ∧
    (round wq 1).γ 4 = 1 ∧ (round wq 1).γ 5 = 1 ∧ (round wq 2).P = univ ∧
    (univ : Finset (Fin 6)) ∈ admColl wq 2 ∧
    ∀ i, claims wq 2 i = (![1/2, 1/2, 1/2, 1/2, 1, 1] : Fin 6 → ℚ) i := by
  decide +kernel

theorem w_egalitarianStable : EgalitarianStable w := by
  rw [w_eq_cast, egalitarianStable_cast]
  refine ⟨2, ⟨by norm_num, w_trace.2.2.2.2.1, ?_⟩, w_trace.2.2.2.2.2.1⟩
  intro j hj hj2
  obtain rfl : j = 1 := by omega
  decide +kernel

theorem w_exact : IsExact w := by
  rw [w_eq_translate_v]; exact isExact_translate _ v_exact

theorem w_stableCore : HasStableCore w := by
  rw [w_eq_translate_v]; exact hasStableCore_translate _ v_stableCore

/-- **Corollary 2.** Egalitarian stability is not preserved by `w ↦ w + c`, even among
exact games with a stable core (here both games are also monotone and superadditive). -/
theorem corollary2 :
    IsExact w ∧ HasStableCore w ∧ EgalitarianStable w ∧
    IsExact (translate w cvec) ∧ HasStableCore (translate w cvec) ∧
    ¬ EgalitarianStable (translate w cvec) := by
  rw [← v_eq_translate_w]
  exact ⟨w_exact, w_stableCore, w_egalitarianStable, v_exact, v_stableCore,
    v_not_egalitarianStable⟩

/-- The remark after Corollary 2: for any game `g` on `n ≥ 1` players and any
`x ∈ Core(g)`, the game `g - x` is egalitarian stable. -/
theorem translate_neg_core_stable {n : ℕ} (hn : 0 < n) (g : Finset (Fin n) → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Core g) : EgalitarianStable (translate g (-x)) := by
  apply stable_of_nonpos hn
  · intro S
    have := hx.1 S
    simp only [translate, xs, Pi.neg_apply, sum_neg_distrib] at this ⊢
    linarith
  · have := hx.2
    simp only [translate, xs, Pi.neg_apply, sum_neg_distrib] at this ⊢
    linarith

/-- The instance used in the paper: `v - x_t` is exact, has a stable core and is
egalitarian stable, while its translate `v` is not. -/
theorem v_minus_xt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsExact (translate v (-xt t)) ∧ HasStableCore (translate v (-xt t)) ∧
    EgalitarianStable (translate v (-xt t)) :=
  ⟨isExact_translate _ v_exact, hasStableCore_translate _ v_stableCore,
    translate_neg_core_stable (by norm_num) v (xt_mem_core h0 h1)⟩

/-! ## Proposition 3: the ray `v_t = w + (t,0,0,0,t,0)` -/

def ct (t : ℝ) : Fin 6 → ℝ := ![t, 0, 0, 0, t, 0]

/-- `v_t` as the minimum of the two generators `U + c(t)` and `V + c(t)`. -/
def vt (t : ℝ) : Finset (Fin 6) → ℝ :=
  gen2 (fun i => (Uq i : ℝ) + ct t i) (fun i => (Vq i : ℝ) + ct t i)

lemma vt_eq_translate (t : ℝ) : vt t = translate v (ct t - cvec) := by
  funext S
  rw [v_eq_translate_w]
  simp only [vt, w, gen2, translate, xs, sum_add_distrib, Pi.sub_apply, sum_sub_distrib]
  rw [min_add_add_right]
  ring

/-- **Proposition 3** (class properties, all `t ≥ 0`): every `v_t` is exact, monotone,
superadditive and has a stable core. -/
theorem vt_properties {t : ℝ} (ht : 0 ≤ t) :
    IsExact (vt t) ∧ IsMonotone (vt t) ∧ IsSuperadditive (vt t) ∧ HasStableCore (vt t) := by
  have hc : ∀ i, 0 ≤ ct t i := by intro i; fin_cases i <;> simp [ct, ht]
  refine ⟨gen2_exact ?_, gen2_monotone ?_ ?_, gen2_superadditive, ?_⟩
  · simp [xs, Fin.sum_univ_six, Uq, Vq, ct]; ring
  · intro i; have := hc i; fin_cases i <;> simp [Uq] at this ⊢ <;> linarith
  · intro i; have := hc i; fin_cases i <;> simp [Vq] at this ⊢ <;> linarith
  · rw [vt_eq_translate]; exact hasStableCore_translate _ v_stableCore

/-- Rational version of `v_t`, for evaluating the procedure at sample points. -/
def vtq (t : ℚ) (S : Finset (Fin 6)) : ℚ :=
  min (∑ i ∈ S, (Uq i + (![t, 0, 0, 0, t, 0] : Fin 6 → ℚ) i))
    (∑ i ∈ S, (Vq i + (![t, 0, 0, 0, t, 0] : Fin 6 → ℚ) i))

/-- The claims formula of Proposition 3. -/
def claimsFormula (t : ℚ) : Fin 6 → ℚ :=
  if t ≤ 2/3 then ![1/2 + 3/4*t, 1/2 + 1/4*t, 1/2 + 3/4*t, 1/2 + 1/4*t, 1 + 1/2*t, 1 + 1/2*t]
  else if t ≤ 1 then ![3/2*t, 1 - 1/2*t, 1, 1 - 1/2*t, 1 + 1/2*t, 1 + 1/2*t]
  else ![t + 1/2, 1/2, 1, 1/2, t + 1/2, 3/2]

/-- The content of Proposition 3 at one parameter value `t`, with terminal round `k`:
the procedure ends in round `k`, the claims equal the displayed formula, and `N` is
admissible in the terminal round iff `t = 0`. -/
def RaySample (t : ℚ) (k : ℕ) : Prop :=
  IsTerminal (vtq t) k ∧ (∀ i, claims (vtq t) k i = claimsFormula t i) ∧
    ((univ : Finset (Fin 6)) ∈ admColl (vtq t) k ↔ t = 0)

/-- **Proposition 3, spot check** at `t = 0` (terminal round 2). -/
theorem ray_zero : RaySample (0 : ℚ) 2 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j; decide +kernel

/-- **Proposition 3, spot check** at `t = 1/3` (terminal round 3). -/
theorem ray_one_third : RaySample (1/3 : ℚ) 3 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j <;> decide +kernel

/-- **Proposition 3, spot check** at `t = 2/3` (terminal round 3). -/
theorem ray_two_thirds : RaySample (2/3 : ℚ) 3 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j <;> decide +kernel

/-- **Proposition 3, spot check** at `t = 4/5` (terminal round 3). -/
theorem ray_four_fifths : RaySample (4/5 : ℚ) 3 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j <;> decide +kernel

/-- **Proposition 3, spot check** at `t = 1` (terminal round 2). -/
theorem ray_one : RaySample (1 : ℚ) 2 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j; decide +kernel

/-- **Proposition 3, spot check** at `t = 3/2` (terminal round 3). -/
theorem ray_three_halves : RaySample (3/2 : ℚ) 3 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j <;> decide +kernel

/-- **Proposition 3, spot check** at `t = 3` (terminal round 3). -/
theorem ray_three : RaySample (3 : ℚ) 3 := by
  refine ⟨⟨by norm_num, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  intro j hj hjk
  interval_cases j <;> decide +kernel

/-- The groups fixed in successive rounds at one sample point of each open interval:
`56 | 13 | 24` at `t = 1/3`, `56 | 1 | 234` at `t = 4/5`, `15 | 36 | 24` at `t = 3/2`. -/
theorem ray_groups :
    (round (vtq (1/3)) 1).P = {4, 5} ∧ (round (vtq (1/3)) 2).P = {0, 2, 4, 5} ∧
    (round (vtq (4/5)) 1).P = {4, 5} ∧ (round (vtq (4/5)) 2).P = {0, 4, 5} ∧
    (round (vtq (3/2)) 1).P = {0, 4} ∧ (round (vtq (3/2)) 2).P = {0, 2, 4, 5} := by
  decide +kernel

/-- At a sample point, `v_t` (read over `ℝ`) is egalitarian stable iff `t = 0`. -/
theorem RaySample.stable_iff {t : ℚ} {k : ℕ} (h : RaySample t k) :
    (EgalitarianStable (castGame (vtq t)) ↔ t = 0) := by
  rw [egalitarianStable_cast]
  obtain ⟨hT, -, hN⟩ := h
  constructor
  · rintro ⟨k', hk', hmem⟩
    obtain rfl := hk'.unique hT
    exact hN.mp hmem
  · intro h0; exact ⟨k, hT, hN.mpr h0⟩

lemma vtq_cast (t : ℚ) : castGame (vtq t) = vt (t : ℝ) := by
  funext S
  simp only [castGame, vtq, vt, gen2, xs, ct]
  push_cast
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> fin_cases i <;> simp

end P6
