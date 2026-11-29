import Mathlib

/-!
# Exact Rational Cores: Balanced-Wall Ladder, `NA-BFI Thm 5*`, `(1/4)^4` Barrier, and Prop. 2.1/2.3 Identities

This module provides kernel-checked rational proofs for the exact algebraic
and linear-programming cores of the companion manuscript
`paper/smooth_shifted_liouville_bilinear.pdf`:

1. Proposition 2.1(1): exact invariants and geometric contraction `(7/25)^(j-1)`
   of the finite `k`-step smooth spectral large sieve recursion.
2. Theorem 2: the 4-rung 1D ladder on the balanced Bombieri--Vinogradov wall
   `α₂ = 1/2` (`89/96`, `137/144`, `185/192`, `1` for smooth `N`), including
   direct certification of the smooth rung from Proposition 2.1(2).
3. Section 5.2: exact 1D obstructions on `[2/3, 71/96] × {1/2}`
   (`BC-TI×TI` `10/19` cap, Selberg--Hooley/CS+Weil `1/18` gap, and Kim--Sarnak tie `1`).
4. Proposition 2.2(5): the upgraded Kim--Sarnak `NA-BFI Thm 5*` corner `99/284 < 3/8`
   and the `q + 2r < 1` boundary counterexample (`+3/50`).
5. Section 5.1: parametric `(1/4)^4` structural barrier inequalities across all
   `0 < δ ≤ 1/100` and all `0 ≤ Θ ≤ 7/32` (covering both Kim--Sarnak and Ramanujan).
6. Proposition 2.3: exact `N₀`-independent Hecke--Kuznetsov cancellation
   `|a'| M₀ L_dual / (C² R₂) = |a|/x` and full `Lemma 18.7` `d₀`-exponent contraction
   `d₀^(-7/64) ≤ 1`.
-/

namespace SmoothShiftedBilinear.BalancedWall

/-- Kim--Sarnak (2003) eigenvalue/Hecke exponent `θ_KS = 7/64`. -/
def thetaKS : ℚ := 7 / 64

/-- Doubled Kim--Sarnak exponent `Θ = 2 θ_KS = 7/32`. -/
def Theta : ℚ := 7 / 32

theorem Theta_eq_two_thetaKS : Theta = 2 * thetaKS := by
  norm_num [Theta, thetaKS]

/-! ## 1. Proposition 2.1(1): `k`-step Smooth Spectral Large Sieve Recursion -/

/-- One step of the Proposition 2.1(1) recursion `(a_j, b_j, c_j, d_j)`. -/
def recStep (p : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let (a, b, _, _) := p
  let r := b / a
  (1 + Theta - 2 * Theta * r, 1 - Theta * r, Theta * r, 1 - 2 * Theta * r)

/-- Iterated recursion sequence starting from `(a₀, b₀, c₀, d₀) = (Θ, 0, 1, -1)`. -/
def recSeq : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (Theta, 0, 1, -1)
  | j + 1 => recStep (recSeq j)

/-- For every `j ≥ 1`, the `k`-step smooth spectral large sieve recursion preserves
all linear invariants and contracts `a_j / b_j - 1` geometrically at rate `7/25`. -/
theorem prop21_rec_invariants :
    ∀ j : ℕ, 1 ≤ j →
      let p := recSeq j
      let a := p.1
      let b := p.2.1
      let c := p.2.2.1
      let d := p.2.2.2
      b + c = 1 ∧ d = 2 * b - 1 ∧ a - d = Theta ∧
      0 < b ∧ b < a ∧
      a / b - 1 ≤ (7 / 32 : ℚ) * (7 / 25 : ℚ) ^ (j - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [recSeq, recStep, Theta]
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      obtain ⟨_, _, _, hb_pos, hba, hratio⟩ := ih hm
      set p := recSeq (m + 1) with hp_def
      set a := p.1
      set b := p.2.1
      have ha_pos : 0 < a := lt_trans hb_pos hba
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have hr_lt : b / a < 1 := (div_lt_one ha_pos).2 hba
      have hr_pos : 0 < b / a := div_pos hb_pos ha_pos
      change (1 - Theta * (b / a)) + (Theta * (b / a)) = 1 ∧
        (1 - 2 * Theta * (b / a)) = 2 * (1 - Theta * (b / a)) - 1 ∧
        (1 + Theta - 2 * Theta * (b / a)) - (1 - 2 * Theta * (b / a)) = Theta ∧
        0 < 1 - Theta * (b / a) ∧
        1 - Theta * (b / a) < 1 + Theta - 2 * Theta * (b / a) ∧
        (1 + Theta - 2 * Theta * (b / a)) / (1 - Theta * (b / a)) - 1 ≤
          (7 / 32 : ℚ) * (7 / 25 : ℚ) ^ (m + 1)
      have hb'_pos : 0 < 1 - Theta * (b / a) := by
        unfold Theta
        nlinarith
      have hba' : 1 - Theta * (b / a) < 1 + Theta - 2 * Theta * (b / a) := by
        unfold Theta
        nlinarith
      have hstep_le :
          (1 + Theta - 2 * Theta * (b / a)) / (1 - Theta * (b / a)) - 1 ≤
            (7 / 25 : ℚ) * (a / b - 1) := by
        have hden : 0 < a - Theta * b := by
          unfold Theta
          nlinarith
        have hden_ne : 1 - Theta * (b / a) ≠ 0 := ne_of_gt hb'_pos
        rw [div_sub_one hden_ne, div_le_iff₀ hb'_pos]
        have hmul : (1 + Theta - 2 * Theta * (b / a)) - (1 - Theta * (b / a)) =
            Theta * (1 - b / a) := by ring
        rw [hmul]
        have hdiff :
            (7 / 25 : ℚ) * (a / b - 1) * (1 - Theta * (b / a)) - Theta * (1 - b / a) =
              (7 / 25 : ℚ) * (a - b) ^ 2 / (a * b) := by
          unfold Theta
          field_simp [ha_ne, hb_ne]
          ring
        have hnn : 0 ≤ (7 / 25 : ℚ) * (a - b) ^ 2 / (a * b) := by
          positivity
        linarith
      have hgeom :
          (7 / 25 : ℚ) * (a / b - 1) ≤ (7 / 32 : ℚ) * (7 / 25 : ℚ) ^ (m + 1) := by
        have hpow : (7 / 32 : ℚ) * (7 / 25 : ℚ) ^ (m + 1) =
            (7 / 25 : ℚ) * ((7 / 32 : ℚ) * (7 / 25 : ℚ) ^ m) := by
          rw [pow_succ']
          ring
        rw [hpow]
        have hhr : a / b - 1 ≤ (7 / 32 : ℚ) * (7 / 25 : ℚ) ^ m := by
          simpa using hratio
        nlinarith
      refine ⟨by ring, by ring, by ring, hb'_pos, hba', le_trans hstep_le hgeom⟩

/-! ## 2. Proposition 2.1(2) Quintilinear Bound and Theorem 2 Balanced-Wall Ladder -/

/-- Exact Proposition 2.1(2) zero-shrinkage smooth quintilinear Kloosterman log-exponent
`|K|² / ||b||₂²` for parameters `(C, D, N_kl, R, S)` and spectral exponent `TH`. -/
def naAbl23PlusSq (C D N_kl R S TH : ℚ) : ℚ :=
  let Q_lev := R + S
  let M_dual := max 0 (C + S - D)
  let Lam := max 0 (N_kl - Q_lev)
  let M_yl := max M_dual (max (1 + M_dual + N_kl - Q_lev) (2 * C + S))
  let M1 := max (Q_lev + M_dual)
    (max ((2 - TH) * M_dual + TH * M_yl)
         (Q_lev + M_dual + TH * (M_yl - 2 * Q_lev)))
  max (2 * D + R + Lam + M1) (2 * D + N_kl + R)

/-- Exact log-exponent excess of the four `BFI86` §13 + `ABL21` Theorem 2.3 terms
on the balanced Bombieri--Vinogradov wall `α₂ = 1/2`, with unfactored shift exponent `a_eff`. -/
def bfi13BalancedExcess (α₁ a_eff : ℚ) : ℚ :=
  let Q : ℚ := 1 / 2
  let N : ℚ := 1 - α₁
  let H : ℚ := 2 * Q - α₁
  let N_kl : ℚ := H + N
  let target : ℚ := 1 + 2 * Q + N
  let t1 : ℚ := a_eff * Theta + Q + N + max (2 * N) N_kl + max Q (N + Q)
  let t2 : ℚ := a_eff * Theta + 1 + N + N_kl + N
  let t3 : ℚ := 3 * Q + N + (1 / 2) * (N + max (2 * N) N_kl)
  let t4 : ℚ := 2 * Q + N_kl + N
  max (max t1 t2) (max t3 t4) - target

/-- Upper `α₁` cutoff on the balanced wall `α₂ = 1/2` as a function of `a_eff`. -/
def balancedCutoff (a_eff : ℚ) : ℚ := 1 - (1 - a_eff * Theta) / 3

/-- Length of the residual 1D gap `[2/3, balancedCutoff a_eff]` on `α₂ = 1/2`. -/
def balancedGap (a_eff : ℚ) : ℚ := balancedCutoff a_eff - 2 / 3

/-- Total 1D coverage of `(0, 1) × {1/2}` combining `(0, 2/3)` and `(balancedCutoff a_eff, 1)`. -/
def balancedCoverage (a_eff : ℚ) : ℚ := 1 - balancedGap a_eff

theorem bfi13_balanced_xmax_sq (α₁ : ℚ) :
    (1 : ℚ) + 2 * (1 - α₁) - (2 * (1 / 2 : ℚ) + 2 * (1 - α₁)) = 0 := by
  ring

/-- For every `a_eff ≥ 0` and `α₁ ≤ 1`, the `BFI86` §13 + `ABL21` Theorem 2.3 bound
achieves strict power saving on `α₂ = 1/2` if and only if `α₁ > balancedCutoff a_eff`. -/
theorem bfi13_balanced_threshold_iff {α₁ a_eff : ℚ} (ha : 0 ≤ a_eff) (h1 : α₁ ≤ 1) :
    bfi13BalancedExcess α₁ a_eff < 0 ↔ balancedCutoff a_eff < α₁ := by
  unfold bfi13BalancedExcess balancedCutoff Theta
  dsimp only
  have hN : 0 ≤ 1 - α₁ := by linarith
  have hH : 2 * (1 / 2 : ℚ) - α₁ + (1 - α₁) = 2 * (1 - α₁) := by ring
  rw [hH, max_self, max_eq_right (by linarith : (1 / 2 : ℚ) ≤ 1 - α₁ + 1 / 2)]
  constructor
  · intro h
    have ht1 : a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁ + 1 / 2) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) := by
      have hle : a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁ + 1 / 2) ≤
          max (max (a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁ + 1 / 2))
                   (a_eff * (7 / 32 : ℚ) + 1 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁)))
              (max (3 * (1 / 2 : ℚ) + (1 - α₁) + 1 / 2 * (1 - α₁ + 2 * (1 - α₁)))
                   (2 * (1 / 2 : ℚ) + 2 * (1 - α₁) + (1 - α₁))) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    linarith
  · intro h
    have ht1 : a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁ + 1 / 2) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) := by linarith
    have ht2 : a_eff * (7 / 32 : ℚ) + 1 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) := by linarith
    have ht3 : 3 * (1 / 2 : ℚ) + (1 - α₁) + 1 / 2 * (1 - α₁ + 2 * (1 - α₁)) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) := by linarith
    have ht4 : 2 * (1 / 2 : ℚ) + 2 * (1 - α₁) + (1 - α₁) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) := by linarith
    have hmax : max (max (a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁ + 1 / 2))
                         (a_eff * (7 / 32 : ℚ) + 1 + (1 - α₁) + 2 * (1 - α₁) + (1 - α₁)))
                    (max (3 * (1 / 2 : ℚ) + (1 - α₁) + 1 / 2 * (1 - α₁ + 2 * (1 - α₁)))
                         (2 * (1 / 2 : ℚ) + 2 * (1 - α₁) + (1 - α₁))) <
        1 + 2 * (1 / 2 : ℚ) + (1 - α₁) :=
      max_lt (max_lt ht1 ht2) (max_lt ht3 ht4)
    linarith

/-- At the exact cutoff `α₁ = balancedCutoff a_eff`, the excess vanishes identically. -/
theorem bfi13_balanced_cutoff_eq_zero {a_eff : ℚ} (ha : 0 ≤ a_eff) (ha1 : a_eff ≤ 1) :
    bfi13BalancedExcess (balancedCutoff a_eff) a_eff = 0 := by
  unfold bfi13BalancedExcess balancedCutoff Theta
  dsimp only
  have hN : 0 ≤ 1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3) := by linarith
  have hH : 2 * (1 / 2 : ℚ) - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3) +
      (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) =
      2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) := by ring
  have hq : (1 / 2 : ℚ) ≤ 1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3) + 1 / 2 := by linarith
  rw [hH, max_self, max_eq_right hq]
  have h12 :
      a_eff * (7 / 32 : ℚ) + 1 / 2 + (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
          2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
          (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3) + 1 / 2) =
      a_eff * (7 / 32 : ℚ) + 1 + (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
          2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
          (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) := by ring
  rw [h12, max_self]
  have hle3 : 3 * (1 / 2 : ℚ) + (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        1 / 2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3) +
          2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3))) ≤
      a_eff * (7 / 32 : ℚ) + 1 + (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) := by linarith
  have hle4 : 2 * (1 / 2 : ℚ) + 2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) ≤
      a_eff * (7 / 32 : ℚ) + 1 + (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        2 * (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) +
        (1 - (1 - (1 - a_eff * (7 / 32 : ℚ)) / 3)) := by linarith
  rw [max_eq_left (max_le hle3 hle4)]
  ring

/-- Rung 1 (All even `N`, `a_eff = 1`): cutoff `71/96`, gap `7/96`, 1D coverage `89/96`. -/
theorem balanced_ladder_all_even :
    balancedCutoff 1 = 71 / 96 ∧
    balancedGap 1 = 7 / 96 ∧
    balancedCoverage 1 = 89 / 96 ∧
    bfi13BalancedExcess (71 / 96) 1 = 0 ∧
    ∀ α₁ : ℚ, 71 / 96 < α₁ → α₁ ≤ 1 → bfi13BalancedExcess α₁ 1 < 0 := by
  have hc : balancedCutoff 1 = 71 / 96 := by norm_num [balancedCutoff, Theta]
  refine ⟨hc, by norm_num [balancedGap, balancedCutoff, Theta],
    by norm_num [balancedCoverage, balancedGap, balancedCutoff, Theta], ?_, ?_⟩
  · rw [← hc]
    exact bfi13_balanced_cutoff_eq_zero (by norm_num) (by norm_num)
  · intro α₁ hlo hhi
    rw [bfi13_balanced_threshold_iff (by norm_num) hhi, hc]
    exact hlo

/-- Rung 2 (Composite `N` with factor `N^(1/3)`, `a_eff = 2/3`): cutoff `103/144`, gap `7/144`, coverage `137/144`. -/
theorem balanced_ladder_composite_third :
    balancedCutoff (2 / 3) = 103 / 144 ∧
    balancedGap (2 / 3) = 7 / 144 ∧
    balancedCoverage (2 / 3) = 137 / 144 ∧
    bfi13BalancedExcess (103 / 144) (2 / 3) = 0 ∧
    ∀ α₁ : ℚ, 103 / 144 < α₁ → α₁ ≤ 1 → bfi13BalancedExcess α₁ (2 / 3) < 0 := by
  have hc : balancedCutoff (2 / 3) = 103 / 144 := by norm_num [balancedCutoff, Theta]
  refine ⟨hc, by norm_num [balancedGap, balancedCutoff, Theta],
    by norm_num [balancedCoverage, balancedGap, balancedCutoff, Theta], ?_, ?_⟩
  · rw [← hc]
    exact bfi13_balanced_cutoff_eq_zero (by norm_num) (by norm_num)
  · intro α₁ hlo hhi
    rw [bfi13_balanced_threshold_iff (by norm_num) hhi, hc]
    exact hlo

/-- Rung 3 (Balanced semiprime `N = 2 p₁ p₂`, `a_eff = 1/2`): cutoff `45/64`, gap `7/192`, coverage `185/192`. -/
theorem balanced_ladder_semiprime_half :
    balancedCutoff (1 / 2) = 45 / 64 ∧
    balancedGap (1 / 2) = 7 / 192 ∧
    balancedCoverage (1 / 2) = 185 / 192 ∧
    bfi13BalancedExcess (45 / 64) (1 / 2) = 0 ∧
    ∀ α₁ : ℚ, 45 / 64 < α₁ → α₁ ≤ 1 → bfi13BalancedExcess α₁ (1 / 2) < 0 := by
  have hc : balancedCutoff (1 / 2) = 45 / 64 := by norm_num [balancedCutoff, Theta]
  refine ⟨hc, by norm_num [balancedGap, balancedCutoff, Theta],
    by norm_num [balancedCoverage, balancedGap, balancedCutoff, Theta], ?_, ?_⟩
  · rw [← hc]
    exact bfi13_balanced_cutoff_eq_zero (by norm_num) (by norm_num)
  · intro α₁ hlo hhi
    rw [bfi13_balanced_threshold_iff (by norm_num) hhi, hc]
    exact hlo

/-- Rung 4 (Smooth even `N`, `a_eff = 0`): cutoff `2/3`, gap `0`, 1D coverage `1` (100% of the balanced line). -/
theorem balanced_ladder_smooth :
    balancedCutoff 0 = 2 / 3 ∧
    balancedGap 0 = 0 ∧
    balancedCoverage 0 = 1 ∧
    bfi13BalancedExcess (2 / 3) 0 = 0 ∧
    ∀ α₁ : ℚ, 2 / 3 < α₁ → α₁ ≤ 1 → bfi13BalancedExcess α₁ 0 < 0 := by
  have hc : balancedCutoff 0 = 2 / 3 := by norm_num [balancedCutoff, Theta]
  refine ⟨hc, by norm_num [balancedGap, balancedCutoff, Theta],
    by norm_num [balancedCoverage, balancedGap, balancedCutoff, Theta], ?_, ?_⟩
  · rw [← hc]
    exact bfi13_balanced_cutoff_eq_zero (by norm_num) (by norm_num)
  · intro α₁ hlo hhi
    rw [bfi13_balanced_threshold_iff (by norm_num) hhi, hc]
    exact hlo

/-- Direct Proposition 2.1(2) certification of Rung 4 (Smooth even `N`): for all
`α₁ ∈ (2/3, 1]`, the zero-shrinkage smooth quintilinear bound strictly beats the target `3 - α₁`. -/
theorem na_abl23_plus_smooth_balanced {α₁ : ℚ} (hlo : 2 / 3 < α₁) (hhi : α₁ ≤ 1) :
    naAbl23PlusSq (1 / 2) (1 / 2) (2 * (1 - α₁)) (1 - α₁) (1 - α₁) Theta < 3 - α₁ := by
  unfold naAbl23PlusSq Theta
  dsimp only
  have h1 : (1 / 2 : ℚ) + (1 - α₁) - 1 / 2 = 1 - α₁ := by ring
  have h2 : 2 * (1 - α₁) - ((1 - α₁) + (1 - α₁)) = 0 := by ring
  rw [h1, h2, max_eq_right (by linarith : (0 : ℚ) ≤ 1 - α₁), max_self]
  have h3 : (1 : ℚ) + (1 - α₁) + 2 * (1 - α₁) - ((1 - α₁) + (1 - α₁)) = 2 - α₁ := by ring
  have h4 : 2 * (1 / 2 : ℚ) + (1 - α₁) = 2 - α₁ := by ring
  rw [h3, h4, max_self, max_eq_right (by linarith : 1 - α₁ ≤ 2 - α₁)]
  apply max_lt
  · have hm1 : (1 - α₁) + (1 - α₁) + (1 - α₁) < 1 := by linarith
    have hm2 : (2 - 7 / 32 : ℚ) * (1 - α₁) + 7 / 32 * (2 - α₁) < 1 := by linarith
    have hm3 : (1 - α₁) + (1 - α₁) + (1 - α₁) +
        7 / 32 * (2 - α₁ - 2 * ((1 - α₁) + (1 - α₁))) < 1 := by linarith
    have hM1 : max ((1 - α₁) + (1 - α₁) + (1 - α₁))
        (max ((2 - 7 / 32 : ℚ) * (1 - α₁) + 7 / 32 * (2 - α₁))
             ((1 - α₁) + (1 - α₁) + (1 - α₁) +
               7 / 32 * (2 - α₁ - 2 * ((1 - α₁) + (1 - α₁))))) < 1 :=
      max_lt hm1 (max_lt hm2 hm3)
    linarith
  · linarith

/-! ## 3. Section 5.2: Exact 1D Balanced-Wall Obstructions on `[2/3, 71/96] × {1/2}` -/

/-- Bettin--Chandee (2018) `Type I × Type I` cap on the balanced wall `α₂ = 1/2` is `10/19`. -/
theorem bc_tixti_cap_half (α₁ : ℚ) : 19 * α₁ + 7 < 17 ↔ α₁ < 10 / 19 := by
  constructor <;> intro h <;> linarith

/-- Everywhere on `α₁ ≥ 2/3`, direct `BC-TI×TI` has deficit at least `+2/15 > 0`. -/
theorem bc_tixti_deficit_on_gap {α₁ : ℚ} (h : 2 / 3 ≤ α₁) :
    (2 / 15 : ℚ) ≤ (19 * α₁ - 10) / 20 ∧ 0 < (19 * α₁ - 10) / 20 := by
  constructor <;> linarith

/-- Exact Kim--Sarnak tie on `α₂ = 1/2`: `7/32 + 3 * (25/96) = 1`. -/
theorem ks_tie_all_even : Theta + 3 * (1 - (71 / 96 : ℚ)) = 1 := by
  norm_num [Theta]

/-- General Kim--Sarnak tie at every rung of the balanced-wall ladder. -/
theorem ks_tie_general (a_eff : ℚ) : a_eff * Theta + 3 * (1 - balancedCutoff a_eff) = 1 := by
  unfold balancedCutoff
  ring

/-- Exact Selberg--Hooley / CS+Weil gap at `(2/3, 1/2)`: `α₂`-gap `1/18` and dispersion deficit `1/12`. -/
theorem cs_weil_gap_half :
    (1 / 2 : ℚ) - (2 - 2 / 3 : ℚ) / 3 = 1 / 18 ∧
    (3 / 2 : ℚ) * ((1 / 2 : ℚ) - (2 - 2 / 3 : ℚ) / 3) = 1 / 12 := by
  norm_num

/-! ## 4. Proposition 2.2(5): Upgraded `NA-BFI Thm 5*` Corner `99/284 < 3/8` -/

/-- Five-term maximum threshold of Proposition 2.2(5) (`NA-BFI Thm 5*`). -/
def naBfi5Threshold (q r TH : ℚ) : ℚ :=
  max q (max (3 * q + 4 * r - 2)
    (max (q + 4 * r - 1)
      (max ((2 * r + TH * (q + 1)) / (2 + TH))
           ((q + 4 * (1 - TH) * r + 2 * TH - 1) / (1 + 2 * TH)))))

/-- Exact linear log-exponent excess of `NA-BFI Thm 5*` (`BFI86` §12 + Proposition 2.1(2)). -/
def naBfi5Excess (q r m TH : ℚ) : ℚ :=
  let K_sq := naAbl23PlusSq (1 - m) q (q + 2 * r - m) (2 * r) 0 TH
  let b2_sq := max (2 * (q + 2 * r - m)) (3 * (q + r - m) + r)
  let target := 2 * (1 + q + 2 * r - m)
  max (q - m) ((K_sq + b2_sq - target) / 2)

/-- At the balanced corner `(q, r) = (1/4, 1/4)`, Kim--Sarnak upgrades `NA-BFI Thm 5*`
to `99/284 < 3/8`, with exact zero excess at `m = 99/284`. -/
theorem naBfi5_corner_99_284 :
    naBfi5Threshold (1 / 4) (1 / 4) Theta = 99 / 284 ∧
    (99 / 284 : ℚ) < 3 / 8 ∧
    naBfi5Excess (1 / 4) (1 / 4) (99 / 284) Theta = 0 := by
  norm_num [naBfi5Threshold, naBfi5Excess, naAbl23PlusSq, Theta]

/-- Strictly above `99/284` (up to `3/4`), `NA-BFI Thm 5*` achieves strict saving at `(1/4, 1/4)`. -/
theorem naBfi5_corner_strict_saving {m : ℚ} (hlo : 99 / 284 < m) (hhi : m ≤ 3 / 4) :
    naBfi5Excess (1 / 4) (1 / 4) m Theta < 0 := by
  unfold naBfi5Excess naAbl23PlusSq Theta
  dsimp only
  have hm_dual : (0 : ℚ) ≤ 1 - m + 0 - 1 / 4 := by linarith
  have hlam : (1 / 4 : ℚ) + 2 * (1 / 4) - m - (2 * (1 / 4) + 0) ≤ 0 := by linarith
  rw [max_eq_right hm_dual, max_eq_left hlam]
  have hb2 : 3 * ((1 / 4 : ℚ) + 1 / 4 - m) + 1 / 4 ≤ 2 * (1 / 4 + 2 * (1 / 4) - m) := by linarith
  rw [max_eq_left hb2]
  have hmyl1 : (1 : ℚ) + (1 - m + 0 - 1 / 4) + (1 / 4 + 2 * (1 / 4) - m) - (2 * (1 / 4) + 0) =
      2 - 2 * m := by ring
  have hmyl2 : 2 * (1 - m) + (0 : ℚ) = 2 - 2 * m := by ring
  rw [hmyl1, hmyl2, max_self, max_eq_right (by linarith : 1 - m + 0 - 1 / 4 ≤ 2 - 2 * m)]
  apply max_lt
  · linarith
  · have ht1 : 2 * (1 / 4 : ℚ) + 2 * (1 / 4) + 0 +
        (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4)) + 2 * (1 / 4 + 2 * (1 / 4) - m) <
        2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by linarith
    have ht2 : 2 * (1 / 4 : ℚ) + 2 * (1 / 4) + 0 +
        ((2 - 7 / 32) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m)) +
        2 * (1 / 4 + 2 * (1 / 4) - m) <
        2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by linarith
    have ht3 : 2 * (1 / 4 : ℚ) + 2 * (1 / 4) + 0 +
        (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4) +
          7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0))) +
        2 * (1 / 4 + 2 * (1 / 4) - m) <
        2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by linarith
    have hdiag : 2 * (1 / 4 : ℚ) + (1 / 4 + 2 * (1 / 4) - m) + 2 * (1 / 4) +
        2 * (1 / 4 + 2 * (1 / 4) - m) <
        2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by linarith
    have hK : max (2 * (1 / 4 : ℚ) + 2 * (1 / 4) + 0 +
          max (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4))
            (max ((2 - 7 / 32) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m))
                 (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4) +
                   7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0)))))
        (2 * (1 / 4 : ℚ) + (1 / 4 + 2 * (1 / 4) - m) + 2 * (1 / 4)) +
        2 * (1 / 4 + 2 * (1 / 4) - m) <
        2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by
      have hM1 : max (2 * (1 / 4 : ℚ) + 0 + (1 - m + 0 - 1 / 4))
          (max ((2 - 7 / 32) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m))
               (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4) +
                 7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0)))) +
          (2 * (1 / 4) + 2 * (1 / 4) + 0) + 2 * (1 / 4 + 2 * (1 / 4) - m) <
          2 * (1 + 1 / 4 + 2 * (1 / 4) - m) := by
        rcases max_cases (2 * (1 / 4 : ℚ) + 0 + (1 - m + 0 - 1 / 4))
          (max ((2 - 7 / 32 : ℚ) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m))
               (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4) +
                 7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0)))) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith
        · rw [h]
          rcases max_cases ((2 - 7 / 32 : ℚ) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m))
            (2 * (1 / 4 : ℚ) + 0 + (1 - m + 0 - 1 / 4) +
              7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0))) with ⟨h', _⟩ | ⟨h', _⟩
          · rw [h']; linarith
          · rw [h']; linarith
      rcases max_cases (2 * (1 / 4 : ℚ) + 2 * (1 / 4) + 0 +
          max (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4))
            (max ((2 - 7 / 32) * (1 - m + 0 - 1 / 4) + 7 / 32 * (2 - 2 * m))
                 (2 * (1 / 4) + 0 + (1 - m + 0 - 1 / 4) +
                   7 / 32 * (2 - 2 * m - 2 * (2 * (1 / 4) + 0)))))
        (2 * (1 / 4 : ℚ) + (1 / 4 + 2 * (1 / 4) - m) + 2 * (1 / 4)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith
      · rw [h]; linarith
    linarith

/-- Necessity of `q + 2r < 1` in Proposition 2.2(5): at `(q, r, m) = (2/25, 19/40, 99/100)`,
the squared excess equals `+3/50 > 0`. -/
theorem naBfi5_counterexample_q_add_2r_ge_1 :
    2 * naBfi5Excess (2 / 25) (19 / 40) (99 / 100) Theta = 3 / 50 ∧
    0 < naBfi5Excess (2 / 25) (19 / 40) (99 / 100) Theta := by
  norm_num [naBfi5Excess, naAbl23PlusSq, Theta]

/-! ## 5. Section 5.1: Parametric `(1/4)^4` Structural Barrier Inequalities -/

/-- The Bettin--Chandee `Type I × Type I` excess at `(1/4)^4` is strictly positive for all `δ ≥ 0`. -/
theorem bc_quarter_barrier_pos {δ : ℚ} (hδ : 0 ≤ δ) :
    (0 : ℚ) < 17 / 80 + 7 / 10 * δ := by
  linarith

/-- All seven peer-reviewed dispersion, spectral, and trilinear engines in Section 5.1
have strictly positive excess at `(1/4)^4` for every `0 < δ ≤ 1/100` and every `0 ≤ TH ≤ 7/32`
(simultaneously covering both Kim--Sarnak `7/32` and the Ramanujan--Petersson limit `0`). -/
theorem quarter_power_four_barrier {δ TH : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hTH0 : 0 ≤ TH) (hTH1 : TH ≤ Theta) :
    let a₁ : ℚ := 1 / 4 + δ / 4
    let a₂ : ℚ := 1 / 4 + 3 * δ / 4
    let Q : ℚ := 1 / 2 + δ
    (0 : ℚ) < 1 / 4 - (1 / 6 - (4 + 2 * TH) / (6 * (1 - TH)) * δ) ∧
    (0 : ℚ) < min (a₁ - 1 / 4) (1 / 2 - (1 - a₁) / 2) ∧
    (0 : ℚ) < max a₂ ((2 * a₁ + TH * (a₂ + 1)) / (2 + TH)) - 1 / 4 ∧
    (0 : ℚ) < Q - 1 / 2 ∧
    (0 : ℚ) < 1 / 4 - min (a₁ - 4 * δ) (a₂ / 2 - 2 * δ) ∧
    (0 : ℚ) < (1 / 2 + 4 * (1 / 4) + Q) - 57 / 32 ∧
    (0 : ℚ) < 17 / 80 + 7 / 10 * δ := by
  have hTH_le : TH ≤ 7 / 32 := by simpa [Theta] using hTH1
  have h1mTH : 0 < 1 - TH := by linarith
  have hbfi3_frac : 0 ≤ (4 + 2 * TH) / (6 * (1 - TH)) := by positivity
  have hbfi3 : (0 : ℚ) < 1 / 4 - (1 / 6 - (4 + 2 * TH) / (6 * (1 - TH)) * δ) := by
    have : 0 ≤ (4 + 2 * TH) / (6 * (1 - TH)) * δ := mul_nonneg hbfi3_frac (le_of_lt hδ0)
    linarith
  have hbfi1 : (0 : ℚ) < min ((1 / 4 + δ / 4) - 1 / 4) (1 / 2 - (1 - (1 / 4 + δ / 4)) / 2) :=
    lt_min (by linarith) (by linarith)
  have hbfi5 : (0 : ℚ) <
      max (1 / 4 + 3 * δ / 4)
          ((2 * (1 / 4 + δ / 4) + TH * ((1 / 4 + 3 * δ / 4) + 1)) / (2 + TH)) - 1 / 4 := by
    have hle : 1 / 4 + 3 * δ / 4 ≤
        max (1 / 4 + 3 * δ / 4)
            ((2 * (1 / 4 + δ / 4) + TH * ((1 / 4 + 3 * δ / 4) + 1)) / (2 + TH)) :=
      le_max_left _ _
    linarith
  have hm3 : (0 : ℚ) < 1 / 4 - min ((1 / 4 + δ / 4) - 4 * δ) ((1 / 4 + 3 * δ / 4) / 2 - 2 * δ) := by
    have hle : min ((1 / 4 + δ / 4) - 4 * δ) ((1 / 4 + 3 * δ / 4) / 2 - 2 * δ) ≤
        (1 / 4 + δ / 4) - 4 * δ := min_le_left _ _
    linarith
  refine ⟨hbfi3, hbfi1, hbfi5, by linarith, hm3, by linarith, by linarith⟩

/-! ## 6. Proposition 2.3: Exact `N₀`-Cancellation and `Lemma 18.7` `d₀`-Contraction -/

/-- Exact `N₀`-independent Hecke--Kuznetsov cancellation identity in Proposition 2.3
(`Maynard I` Lemma 18.6, with true level `R₂ = E² N_lem² / (E₀² N₀)`):
`|a'| M₀ L_dual / (C² R₂) = |a| / x` identically. -/
theorem prop23_n0_cancellation (Q k l E d₀ E₀ N₀ : ℚ) :
    let C := k + l
    let D := k
    let K_lem := k + l - E - Q
    let H := Q + k + l - 1
    let N_lem := l
    let a' := 1 - d₀
    let L_d := d₀ + C + 2 * E + K_lem - D - E₀
    let M₀ := H + E + N_lem - E₀ - N₀
    let R₂ := 2 * E + 2 * N_lem - 2 * E₀ - N₀
    (a' + M₀ + L_d) - (2 * C + R₂) = 0 := by
  dsimp only
  ring

/-- Consequence of `prop23_n0_cancellation`: the Kim--Sarnak spectral factor in Proposition 2.3
collapses identically to `(7/64) * (1 - d₀)`, absorbing `|a'|^(7/64)` into `x^(7/64)`. -/
theorem prop23_ks_factor_eq (Q k l E d₀ E₀ N₀ : ℚ) :
    let C := k + l
    let D := k
    let K_lem := k + l - E - Q
    let H := Q + k + l - 1
    let N_lem := l
    let a' := 1 - d₀
    let L_d := d₀ + C + 2 * E + K_lem - D - E₀
    let M₀ := H + E + N_lem - E₀ - N₀
    let R₂ := 2 * E + 2 * N_lem - 2 * E₀ - N₀
    thetaKS * max a' (2 * C + R₂ - M₀ - L_d) = thetaKS * (1 - d₀) := by
  dsimp only
  have heq : 2 * (k + l) + (2 * E + 2 * l - 2 * E₀ - N₀) -
      (Q + k + l - 1 + E + l - E₀ - N₀) -
      (d₀ + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) = 1 - d₀ := by ring
  rw [heq, max_self]

/-- Exact cancellation identity also holds in the diagonal case `Maynard I` Lemma 18.7 (`B''_=`). -/
theorem prop23_lemma18_7_cancellation (Q k l E d₀ E₀ : ℚ) :
    let C := k + l
    let D := k
    let K_lem := k + l - E - Q
    let H := Q + k + l - 1
    let N_lem := l
    let a' := 1 - d₀
    let L_d := d₀ + C + 2 * E + K_lem - D - E₀
    let M₀ := H + E - E₀
    let R₂ := 2 * E + N_lem - 2 * E₀
    (a' + M₀ + L_d) - (2 * C + R₂) = 0 := by
  dsimp only
  ring

/-- Full `Lemma 18.7` (`B''_=`) log-exponent bound as a function of `d₀`. -/
def lemma18_7Bound (Q k l E E₀ S_star d₀ : ℚ) : ℚ :=
  let C := k + l
  let D := k
  let K_lem := k + l - E - Q
  let H := Q + k + l - 1
  let N_lem := l
  let a' := 1 - d₀
  let L_d := d₀ + C + 2 * E + K_lem - D - E₀
  let M₀ := H + E - E₀
  let R₂ := 2 * E + N_lem - 2 * E₀
  let sum_bm := (1 / 2 : ℚ) * (3 * E + H + 2 * K_lem + M₀ + 2 * N_lem - E₀ + max 0 (E₀ + H - E))
  let ks_fac := thetaKS * max a' (2 * C + R₂ - M₀ - L_d)
  let inner := (1 / 2 : ℚ) *
    max (2 * C + R₂)
      (max (a' + M₀ + L_d)
        (max (2 * C + M₀ - S_star)
          (max (2 * C + L_d - S_star)
               (2 * C + L_d + M₀ - R₂ - 2 * S_star))))
  (D - C - 2 * E + E₀ - d₀) + sum_bm + (1 / 2 : ℚ) * L_d + ks_fac + inner

private lemma max5_shift_le {a b c d e x : ℚ} (hx : 0 ≤ x) :
    max a (max b (max c (max (d + x) (e + x)))) ≤
      max a (max b (max c (max d e))) + x := by
  set M := max a (max b (max c (max d e)))
  have ha : a ≤ M := le_max_left _ _
  have hb : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : c ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd : d ≤ M := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have he : e ≤ M := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))

/-- In `Maynard I` Lemma 18.7 (`B''_=`), despite zero congruence saving from `n₁ = n₂`,
the total `d₀`-exponent across outer prefactor, spectral factor, and all five inner terms
contracts by at least `d₀^(-7/64) ≤ 1`. -/
theorem prop23_lemma18_7_d0_contraction (Q k l E E₀ S_star : ℚ) {d₀ : ℚ} (hd : 0 ≤ d₀) :
    lemma18_7Bound Q k l E E₀ S_star d₀ ≤ lemma18_7Bound Q k l E E₀ S_star 0 - thetaKS * d₀ ∧
    -thetaKS * d₀ ≤ 0 := by
  have hneg : -thetaKS * d₀ ≤ 0 := by
    unfold thetaKS
    linarith
  refine ⟨?_, hneg⟩
  unfold lemma18_7Bound
  dsimp only
  have hc_d :
      2 * (k + l) + (2 * E + l - 2 * E₀) - (Q + k + l - 1 + E - E₀) -
        (d₀ + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) = 1 - d₀ := by ring
  have hc_0 :
      2 * (k + l) + (2 * E + l - 2 * E₀) - (Q + k + l - 1 + E - E₀) -
        (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) = 1 - 0 := by ring
  have hs_d :
      (1 - d₀) + (Q + k + l - 1 + E - E₀) +
        (d₀ + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) =
      2 * (k + l) + (2 * E + l - 2 * E₀) := by ring
  have hs_0 :
      (1 - 0) + (Q + k + l - 1 + E - E₀) +
        (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) =
      2 * (k + l) + (2 * E + l - 2 * E₀) := by ring
  have ht4 :
      2 * (k + l) + (d₀ + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) - S_star =
      (2 * (k + l) + (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) - S_star) + d₀ := by ring
  have ht5 :
      2 * (k + l) + (d₀ + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) +
        (Q + k + l - 1 + E - E₀) - (2 * E + l - 2 * E₀) - 2 * S_star =
      (2 * (k + l) + (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) +
        (Q + k + l - 1 + E - E₀) - (2 * E + l - 2 * E₀) - 2 * S_star) + d₀ := by ring
  rw [hc_d, hc_0, hs_d, hs_0, max_self, max_self, ht4, ht5]
  have hmax := max5_shift_le
    (a := 2 * (k + l) + (2 * E + l - 2 * E₀))
    (b := 2 * (k + l) + (2 * E + l - 2 * E₀))
    (c := 2 * (k + l) + (Q + k + l - 1 + E - E₀) - S_star)
    (d := 2 * (k + l) + (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) - S_star)
    (e := 2 * (k + l) + (0 + (k + l) + 2 * E + (k + l - E - Q) - k - E₀) +
      (Q + k + l - 1 + E - E₀) - (2 * E + l - 2 * E₀) - 2 * S_star)
    hd
  linarith

end SmoothShiftedBilinear.BalancedWall
