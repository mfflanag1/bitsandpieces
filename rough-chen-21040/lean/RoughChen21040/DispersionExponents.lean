import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

/-!
# Exact Dispersion Exponents for All-`a` Upgrades (`RoughChen21040`)

Kernel-checked exact rational proofs of the algebraic exponent cores in
`paper/rough_chen_21040.pdf`:
- Lemma S1 shrinkage exponents (`-25/64`, `-7/64`) ensuring `x^{o(1)}` Euler products;
- Theorem B (All-`a` upgrade of Maynard I Proposition 8.3): the exact Lemma 18.9
  cancellation identity `2C + R - (L_dual + M_0) = 1` preserving all four inequalities
  identically under `0 < |a| ≤ C_0 x`, strict positivity of monotonicity exponents,
  failure of naive `DI82` (`T4 = +3/10`, `T5 = +1/4`), exact negative margins under
  Lemma S1 (`max = -13/320 < 0`), universal ceiling `Q < 153/256 < 3/5`, and uniform
  elimination of `(1/5)^5` and `(2/5, 1/5, 1/5, 1/5)` across `(23/288, 1/10)`;
- Theorem A (factored `BFI86` Theorem 5*) and Corollary A.1 (absolute-value `R = 1`);
- Proposition 4.1 (`BFI3 + ABL 2.3`) exact boundary `2d < t < (25 - 128d)/192`,
  including the `2d < t < 4d` regime `(39/8)t + (71/16)d < 25/32`.
-/

namespace RoughChen21040.DispersionExponents

/-- Kim–Sarnak exponent `θ = 7/64`. -/
def kimSarnak : ℚ := 7 / 64

/-- Lemma S1 Euler-product shrinkage exponents: `n_2^{θ - 1/2} = n_2^{-25/64}` and
`K^{-θ} = K^{-7/64}` are both strictly negative. -/
theorem lemmaS1_shrinkage_exponents :
    kimSarnak - 1 / 2 = -25 / 64 ∧ -kimSarnak = -7 / 64 ∧
    kimSarnak - 1 / 2 < 0 ∧ -kimSarnak < 0 := by
  unfold kimSarnak
  norm_num

/-- Lemma 18.9 miracle cancellation identity for the off-diagonal case (`Lemma 18.6`):
in log-`x` scale (`C = K + L`, `D = K`, `K_5 = K + L - E - Q`, `H = Q + K + L - 1`,
`N_5 = L`, `L_dual = C + 2E + K_5 - D`, `R_neq = 2E + 2N_5`, `M0_neq = E + H + N_5`),
the ratio `C^2 R / (L_dual M_0)` equals `x^1` identically in `(K, L, Q, E)`. -/
theorem lemma189_miracle_identity_neq (K L Q E : ℚ) :
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let L_dual := C + 2 * E + K5 - D
    let R_neq := 2 * E + 2 * N5
    let M0_neq := E + H + N5
    (2 * C + R_neq) - (L_dual + M0_neq) = 1 := by
  dsimp only
  ring

/-- Lemma 18.9 miracle cancellation identity for the diagonal case (`Lemma 18.7`):
with `R_eq = 2E + N_5` and `M0_eq = E + H`, the ratio `C^2 R / (L_dual M_0)`
also equals `x^1` identically in `(K, L, Q, E)`. -/
theorem lemma189_miracle_identity_eq (K L Q E : ℚ) :
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let L_dual := C + 2 * E + K5 - D
    let R_eq := 2 * E + N5
    let M0_eq := E + H
    (2 * C + R_eq) - (L_dual + M0_eq) = 1 := by
  dsimp only
  ring

/-- Under `0 < |a'| ≤ C_0 x` (log-`x` exponent `a0 ≤ 1`), the exceptional-spectrum factor
`(a' + C D N_5 / (E H_max R_max))^{7/64}` has exponent identically `7/64`, matching
fixed-`a` Maynard I Proposition 8.3 without any exponent loss. -/
theorem theoremB_exceptional_factor_preserved (K L Q E a0 : ℚ) (ha : a0 ≤ 1) :
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let L_dual := C + 2 * E + K5 - D
    let R_neq := 2 * E + 2 * N5
    let M0_neq := E + H + N5
    let R_eq := 2 * E + N5
    let M0_eq := E + H
    kimSarnak * max a0 ((2 * C + R_neq) - (L_dual + M0_neq)) = kimSarnak ∧
    kimSarnak * max a0 ((2 * C + R_eq) - (L_dual + M0_eq)) = kimSarnak := by
  dsimp only
  have h1 : (2 * (K + L) + (2 * E + 2 * L)) - ((K + L + 2 * E + (K + L - E - Q) - K) + (E + (Q + K + L - 1) + L)) = 1 := by
    ring
  have h2 : (2 * (K + L) + (2 * E + L)) - ((K + L + 2 * E + (K + L - E - Q) - K) + (E + (Q + K + L - 1))) = 1 := by
    ring
  rw [h1, h2, max_eq_right ha]
  exact ⟨mul_one _, mul_one _⟩

/-- For all `a0 ≤ 1`, Term 2 (`a' L_dual M_0`) is dominated by Term 1 (`C^2 R`)
in both Lemma 18.6 and Lemma 18.7, preserving all four inequalities of Theorem B
identically to fixed-`a` Maynard I Proposition 8.3. -/
theorem theoremB_term2_dominated_by_term1 (K L Q E a0 : ℚ) (ha : a0 ≤ 1) :
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let L_dual := C + 2 * E + K5 - D
    let R_neq := 2 * E + 2 * N5
    let M0_neq := E + H + N5
    let R_eq := 2 * E + N5
    let M0_eq := E + H
    a0 + L_dual + M0_neq ≤ 2 * C + R_neq ∧
    a0 + L_dual + M0_eq ≤ 2 * C + R_eq := by
  dsimp only
  constructor <;> linarith

/-- Strict positivity of the monotonicity exponents in `(H', K_5)` for `(2.8)` and `(2.11)`. -/
theorem theoremB_monotonicity_exponents :
    1 - kimSarnak = 57 / 64 ∧ 1 / 2 - kimSarnak = 25 / 64 ∧ 3 / 2 - kimSarnak = 89 / 64 ∧
    0 < 1 - kimSarnak ∧ 0 < 1 / 2 - kimSarnak ∧ 0 < 3 / 2 - kimSarnak := by
  unfold kimSarnak
  norm_num

/-- The exact four admissibility inequalities of Theorem B (All-`a` Maynard I Prop. 8.3),
together with `Q < 7/10`. -/
def TheoremBAdmissible (K L Q : ℚ) : Prop :=
  Q < K + L ∧ Q + K < 1 ∧ K + L < 153 / 224 - Q / 7 ∧ K + 4 * L < 57 / 32 - Q ∧ Q < 7 / 10

/-- Universal level ceiling of Theorem B: combining `Q < K + L` with
`K + L < 153/224 - Q/7` forces `Q < 153/256 < 3/5` for every triple `(K, L, Q)`. -/
theorem theoremB_universal_ceiling {K L Q : ℚ} (h : TheoremBAdmissible K L Q) :
    Q < 153 / 256 ∧ Q < 3 / 5 := by
  obtain ⟨h1, _, h3, _, _⟩ := h
  constructor <;> linarith

/-- Failure of naive `DI82` (absorbing `a'` into `M = a' M_0`) at the critical point
`(K, L, Q, E, a0) = (2/5, 1/5, 1/2, 0, 1)`: Terms 4 and 5 exceed the target `2K + 3L`
by exact positive margins `+3/10` and `+1/4`. -/
theorem way1_naive_DI82_fails_at_fifth :
    let K : ℚ := 2 / 5
    let L : ℚ := 1 / 5
    let Q : ℚ := 1 / 2
    let E : ℚ := 0
    let a0 : ℚ := 1
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let R_kl := 2 * E + 2 * N5
    let M0 := E + H + N5
    let L_kl := C + 2 * E + K5 - D
    let pref := (D - C - 2 * E) + (3 * E + H + M0 + 3 * N5 + L_kl) / 2
    let target := 2 * K + 3 * L
    let M_w1 := a0 + M0
    let exc_w1 := kimSarnak * max 0 ((2 * C + R_kl) - (L_kl + M_w1))
    let T4 := pref + exc_w1 + (2 * C + M_w1) / 2 - target
    let T5 := pref + exc_w1 + (2 * C + L_kl + M_w1 - R_kl) / 2 - target
    T4 = 3 / 10 ∧ T5 = 1 / 4 ∧ 0 < T4 ∧ 0 < T5 := by
  dsimp only
  unfold kimSarnak
  norm_num

/-- Exact negative margins of all five Lemma 18.6 terms under Theorem B (Lemma S1) at
`(K, L, Q, E, a0) = (2/5, 1/5, 1/2, 0, 1)`: `T1 = T2 = -13/320`, `T3 = T4 = -29/320`,
`T5 = -9/64`, with maximum margin `-13/320 < 0`. -/
theorem theoremB_five_terms_margin_at_fifth :
    let K : ℚ := 2 / 5
    let L : ℚ := 1 / 5
    let Q : ℚ := 1 / 2
    let E : ℚ := 0
    let a0 : ℚ := 1
    let C := K + L
    let D := K
    let K5 := K + L - E - Q
    let H := Q + K + L - 1
    let N5 := L
    let R_kl := 2 * E + 2 * N5
    let M0 := E + H + N5
    let L_kl := C + 2 * E + K5 - D
    let pref := (D - C - 2 * E) + (3 * E + H + M0 + 3 * N5 + L_kl) / 2
    let target := 2 * K + 3 * L
    let exc_tb := kimSarnak * max a0 ((2 * C + R_kl) - (L_kl + M0))
    let T1 := pref + exc_tb + (2 * C + R_kl) / 2 - target
    let T2 := pref + exc_tb + (a0 + L_kl + M0) / 2 - target
    let T3 := pref + exc_tb + (2 * C + L_kl) / 2 - target
    let T4 := pref + exc_tb + (2 * C + M0) / 2 - target
    let T5 := pref + exc_tb + (2 * C + L_kl + M0 - R_kl) / 2 - target
    T1 = -13 / 320 ∧ T2 = -13 / 320 ∧ T3 = -29 / 320 ∧ T4 = -29 / 320 ∧ T5 = -9 / 64 ∧
    max (max (max T1 T2) (max T3 T4)) T5 = -13 / 320 ∧
    max (max (max T1 T2) (max T3 T4)) T5 < 0 := by
  dsimp only
  unfold kimSarnak
  norm_num

/-- Uniform elimination of both critical counter-witnesses `(1/5)^5` (`K = 1/5 + 1/5, L = 1/5`)
and `(2/5, 1/5, 1/5, 1/5)` (`K = 2/5, L = 1/5`) by Theorem B across the entire collar
`0 ≤ d < 1/700`. -/
theorem theoremB_eliminates_critical_witnesses (d : ℚ) (hd0 : 0 ≤ d) (hd : d < 1 / 700) :
    TheoremBAdmissible (2 / 5) (1 / 5) (1 / 2 + d) := by
  unfold TheoremBAdmissible
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The five exponent inequalities `(3.1)` of Theorem A (All-`a` `BFI86` Theorem 5*). -/
def TheoremAAdmissible (m q r : ℚ) : Prop :=
  q < m ∧ 71 * m > 7 + 7 * q + 78 * r ∧ 39 * m > 39 * q + 142 * r - 25 ∧
  2 * m > q + 2 * r ∧ m > 3 * q + 4 * r - 2

/-- Factored prime-pair reduction of Theorem A: for `0 ≤ d ≤ 1/20` and `q1 < 1/6`,
all five inequalities of `(3.1)` reduce strictly to `m > q2 = 1/2 + d - q1`. -/
theorem theoremA_factored_reduction (q1 d m : ℚ)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 20) (hq1 : q1 < 1 / 6) (hm : m > 1 / 2 + d - q1) :
    TheoremAAdmissible m (1 / 2 + d - q1) q1 := by
  unfold TheoremAAdmissible
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Absolute-value reduction (Corollary A.1, `R = 1`, `r = 0`): for `1/2 ≤ Q < 2/3`,
all five inequalities of `(3.1)` reduce strictly to `m > Q`. -/
theorem corollaryA1_absval_reduction (Q m : ℚ)
    (hQ0 : 1 / 2 ≤ Q) (hQ1 : Q < 2 / 3) (hm : m > Q) :
    TheoremAAdmissible m Q 0 := by
  unfold TheoremAAdmissible
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Relative `L^2`-shrinkage exponent `σ(α) = min(α, t + 2d, 2t - 2d)` from `(4.4)`. -/
def sigmaBFI3 (a t d : ℚ) : ℚ := min a (min (t + 2 * d) (2 * t - 2 * d))

/-- Proposition 4.1 (`BFI3 + ABL 2.3`): for every `0 ≤ d < 1/100`,
`2d < t < (25 - 128d)/192`, and `0 ≤ α ≤ 4t + 2d`, all four `[ABL21, Theorem 2.3]`
exponent inequalities hold strictly. -/
theorem prop41_all_terms_hold (d t a : ℚ)
    (hd0 : 0 ≤ d) (hd : d < 1 / 100)
    (ht_lo : 2 * d < t) (ht_hi : t < (25 - 128 * d) / 192)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 4 * t + 2 * d) :
    6 * t + 4 * d - a + (7 / 32) * a - sigmaBFI3 a t d < 25 / 32 ∧
    6 * t + 2 * d + (7 / 32) * a - sigmaBFI3 a t d < 25 / 32 ∧
    3 * t + 4 * d < 1 / 2 ∧
    4 * t + 4 * d < 1 := by
  have h1b : 6 * t + 4 * d - a + (7 / 32) * a - sigmaBFI3 a t d < 25 / 32 := by
    have hsig : 0 ≤ sigmaBFI3 a t d := by
      unfold sigmaBFI3
      exact le_min ha0 (le_min (by linarith) (by linarith))
    linarith
  have h1a : 6 * t + 2 * d + (7 / 32) * a - sigmaBFI3 a t d < 25 / 32 := by
    unfold sigmaBFI3
    rcases le_total a (min (t + 2 * d) (2 * t - 2 * d)) with hmin | hmin
    · rw [min_eq_left hmin]
      linarith
    · rw [min_eq_right hmin]
      rcases le_total (t + 2 * d) (2 * t - 2 * d) with htd | htd
      · rw [min_eq_left htd]
        linarith
      · rw [min_eq_right htd]
        linarith
  exact ⟨h1b, h1a, by linarith, by linarith⟩

/-- Explicit small-`t` regime check (`2d < t < 4d`) in Proposition 4.1:
`(39/8)t + (71/16)d < (383/16)d < 25/32` for all `0 ≤ d < 25/766`. -/
theorem prop41_small_t_regime (d t : ℚ)
    (hd0 : 0 ≤ d) (hd : d < 25 / 766) (ht_lo : 2 * d < t) (ht_hi : t < 4 * d) :
    (39 / 8) * t + (71 / 16) * d < (383 / 16) * d ∧ (383 / 16) * d < 25 / 32 := by
  constructor <;> linarith

/-- At `d = 0`, Proposition 4.1 gives exact limit `25/192 > 1/8`. -/
theorem prop41_boundary_at_d0 :
    (25 - 128 * (0 : ℚ)) / 192 = 25 / 192 ∧ (1 : ℚ) / 8 < 25 / 192 := by
  norm_num

end RoughChen21040.DispersionExponents
