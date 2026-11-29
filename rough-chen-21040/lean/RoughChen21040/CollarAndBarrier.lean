import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Lemmas
import RoughChen21040.DispersionExponents

/-!
# Collar `(23/288, 1/10)`, Sharp Barrier `(0, 23/288)`, and Rough-Chen Sieve Domains

Kernel-checked exact rational proofs of:
- Collar geometry (`23/288 < 1/12 < 1/10`, width ratio `29/24`, symmetric span `29/720`);
- Theorem 1 key analytic bounds: elimination of `k ≥ 8`, `k = 3` via Maynard III Prop. 5.4,
  the strictly legal absolute-value gap repair for `x_1 > q_2` (Corollary A.1 + Maynard III
  Prop. 5.3 on `x_1` or its complement `1 - σ - x_1`), and exact derivation of the extremal
  `k = 4` slope `9/37` and lower endpoint `23/288`;
- Sharp `(0, 23/288)` barrier witness `(25/192 + ε, ((1 - t)/3)^3)` failing every genuine
  All-`a` engine (including `BFI86 (9.16)` cap `3 q_1 / 2 < 1/8 < 25/192`, Proposition 4.1,
  Maynard I Prop. 12.2, Maynard III Props. 5.3 & 5.4, Maynard I Lemmas 20.6–20.7 at all
  four factorizations, factored Theorem A, and Theorem B);
- Theorem 2 exact mark-multiplicity (`ω_strip(r) ≤ 3`), linear-sieve domains (`s ∈ [3, 5]`,
  `s_q ∈ [2, 4]`), and `g = 0.21040` admissibility checks.
-/

namespace RoughChen21040.CollarAndBarrier

open RoughChen21040.DispersionExponents

/-- The All-`a` prime-pair collar `(23/288, 1/10)` strictly breaches `1/12`. -/
theorem collar_breaches_one_twelfth :
    (23 : ℚ) / 288 < 1 / 12 ∧ (1 : ℚ) / 12 < 1 / 10 := by
  norm_num

/-- Relative width ratio `29/24` over `(1/12, 1/10)` and symmetric span `29/720`. -/
theorem collar_width_ratio :
    ((1 : ℚ) / 10 - 23 / 288) / ((1 : ℚ) / 10 - 1 / 12) = 29 / 24 ∧
    2 * ((1 : ℚ) / 10 - 23 / 288) = 29 / 720 := by
  norm_num

/-- Explicit level-exceedance ceiling `d_max(q_1)` of Theorem 1 `(5.1)`. -/
def dMaxCollar (q1 : ℚ) : ℚ :=
  min ((9 / 37) * (q1 - 23 / 288)) (min ((1 / 2 - 5 * q1) / 7) (1 / 700))

/-- `d_max(q_1) > 0` throughout the open collar `(23/288, 1/10)`. -/
theorem dMaxCollar_pos (q1 : ℚ) (hlo : 23 / 288 < q1) (hhi : q1 < 1 / 10) :
    0 < dMaxCollar q1 := by
  unfold dMaxCollar
  exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))

/-- Every Heath-Brown tuple with `k ≥ 8` smooth factors is immediately eliminated by
Proposition 4.1 since `8 t_0 > 1` for all `0 ≤ d < 1/700`. -/
theorem collar_k_ge_8_eliminated (d : ℚ) (hd0 : 0 ≤ d) (hd : d < 1 / 700) :
    8 * ((25 - 128 * d) / 192) > 1 := by
  linarith

/-- For `k = 3`, the complementary mass `σ ≤ 2d` lies strictly below the Maynard III
Proposition 5.4 threshold `min(q_1 - 4d, q_2/2 - 2d)` throughout the collar. -/
theorem collar_k3_mayIII_prop54 (q1 d σ : ℚ)
    (hq1 : 23 / 288 < q1) (hd0 : 0 ≤ d) (hd : d < dMaxCollar q1) (hσ : σ ≤ 2 * d) :
    σ < min (q1 - 4 * d) ((1 / 2 + d - q1) / 2 - 2 * d) := by
  have hd700 : d < 1 / 700 := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
  have hq1_hi : q1 < 1 / 10 := by
    have h2 : d < (1 / 2 - 5 * q1) / 7 := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  exact lt_min (by linarith) (by linarith)

/-- Strictly legal absolute-value gap repair for `x_1 > q_2 = 1/2 + d - q_1`:
without ever invoking factored Theorem A at `(Q_2, Q_1)`, every tuple with `x_1 > q_2`
is covered either by Corollary A.1 (`x_1 > 1/2 + d`), or by Maynard III Prop. 5.3 on `x_1`,
or by Maynard III Prop. 5.3 on the complementary subproduct `1 - σ - x_1`. -/
theorem collar_x1_gap_repair (q1 d σ x1 : ℚ)
    (hq1 : 23 / 288 < q1) (hq1_hi : q1 < 1 / 10)
    (hd0 : 0 ≤ d) (hd : d < dMaxCollar q1)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 2 * d)
    (hx1 : 1 / 2 + d - q1 < x1) :
    let Q := 1 / 2 + d
    let q2 := Q - q1
    7 * q2 + 12 * q1 < 4 ∧
    (Q < x1 ∨
     (q2 + 2 * d < x1 ∧ x1 < 1 - q2) ∨
     (q2 + 2 * d < 1 - σ - x1 ∧ 1 - σ - x1 < 1 - q2)) := by
  dsimp only
  have hd700 : d < 1 / 700 := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
  have hd5 : d < (1 / 2 - 5 * q1) / 7 :=
    lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _))
  refine ⟨by linarith, ?_⟩
  by_cases hbig : 1 / 2 + d < x1
  · exact Or.inl hbig
  · by_cases hmid : 1 / 2 + d - q1 + 2 * d < x1
    · exact Or.inr (Or.inl ⟨hmid, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Exact equivalence deriving the lower collar endpoint `q_1 = 23/288` and slope `9/37`
from the extremal `k = 4` configuration `x_4 = t_0`, `x_1 = x_2 = x_3 = (1 - 2d - t_0)/3`. -/
theorem collar_k4_extremal_boundary (q1 d : ℚ) :
    (1 - 2 * d + 2 * ((25 - 128 * d) / 192)) / 3 > 1 / 2 + 3 * d - q1 ↔
    d < (9 / 37) * (q1 - 23 / 288) := by
  constructor <;> intro h <;> linarith

/-- The `BFI86 (9.16)` diagonal cap forces `BFI2` strictly below `1/8 < 25/192`
throughout `(0, 23/288)`. -/
theorem barrier_bfi86_916_cap (q1 : ℚ) (hq1 : q1 < 23 / 288) :
    (3 / 2) * q1 < 1 / 8 ∧ (1 : ℚ) / 8 < 25 / 192 := by
  constructor <;> linarith

/-- Sharpness barrier on `(0, 23/288)`: at `d = 0`, for every `q_1 ∈ (0, 23/288)` and
small `ε > 0`, the `k = 4` witness `(t, u, u, u)` with `t = 25/192 + ε`, `u = (1 - t)/3`
simultaneously violates:
1. Proposition 4.1 (`BFI3 + ABL 2.3`),
2. `BFI86` Theorem 2 (`(9.16)` cap `3 q_1 / 2`),
3. Maynard I Prop. 12.2 (`1/12`),
4. Maynard III Prop. 5.3 (both `t + u < q_2` and `1 - q_2 < 2u`),
5. Maynard III Prop. 5.4 (`q_1 < t`),
6. Theorem A (even factored at `(q_2, q_1)`),
7. Theorem B (all 3-way partitions with `K + L > 1/2`), and
8. Maynard I Lemmas 20.6–20.7 at all four factorizations `(1/2, 0)`, `(q_2, q_1)`, `(q_1, q_2)`, `(0, 1/2)`. -/
theorem barrier_witness_survives_all_engines (q1 eps : ℚ)
    (hq1_lo : 0 < q1) (hq1_hi : q1 < 23 / 288)
    (he_lo : 0 < eps) (he_hi : eps < min (1 / 1000) (23 / 288 - q1)) :
    let t := 25 / 192 + eps
    let u := (1 - t) / 3
    let q2 := 1 / 2 - q1
    -- Exact simplex witness
    t + 3 * u = 1 ∧ 0 < t ∧ t < u ∧
    -- Fails Prop 4.1, BFI86 (9.16), MayI Prop 12.2
    25 / 192 < t ∧ (3 / 2) * q1 < t ∧ 1 / 12 < t ∧
    -- Fails MayIII Prop 5.3 (gap between t+u and 2u straddles (q2, 1-q2))
    t + u < q2 ∧ 1 - q2 < 2 * u ∧
    -- Fails MayIII Prop 5.4 and factored Theorem A
    q1 < t ∧ u < q2 ∧
    -- Fails Theorem B on every 3-way partition with K + L > 1/2
    u + 4 * u + 1 / 2 > 57 / 32 ∧
    (t + 2 * u) + (1 / 2) / 7 > 153 / 224 ∧
    (3 * u) + (1 / 2) / 7 > 153 / 224 ∧
    -- Fails Maynard I Lemmas 20.6-20.7 at all four factorizations (M_rem >= t, N_3 = u)
    2 * t + (7 / 2) * (1 / 2) > 2 ∧
    u < t + (5 / 2) * q2 + 3 * q1 - 1 ∧
    u < t + (5 / 2) * q1 + 3 * q2 - 1 ∧
    u < t + 3 * (1 / 2) - 1 := by
  dsimp only
  have he1 : eps < 1 / 1000 := lt_of_lt_of_le he_hi (min_le_left _ _)
  have he2 : eps < 23 / 288 - q1 := lt_of_lt_of_le he_hi (min_le_right _ _)
  refine ⟨by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith,
          by linarith, by linarith,
          by linarith, by linarith,
          by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

-- ============================================================================
-- Theorem 2: Exact Mark-Multiplicity & Linear Sieve Domains (g = 0.21040)
-- ============================================================================

/-- Unchanged strip and debit parameters from `rough-chen-20912`. -/
def bStrip : ℚ := 1532 / 10000
def aStrip : ℚ := 1898 / 10000
def cMark : ℚ := 43 / 100
def thetaDebit : ℚ := 5126 / 10000
def g20912 : ℚ := 20912 / 100000
def g21040 : ℚ := 21040 / 100000

/-- Strip mark multiplicity bound: `4 * b > 3/5`, so at most `3` strip primes
`q ∈ [N^b, N^a)` can divide any modulus `r ≤ N^θ` with `θ ≤ 3/5` (`ω_strip(r) ≤ 3`). -/
theorem theorem2_strip_mark_multiplicity :
    4 * bStrip > 3 / 5 ∧ 3 * bStrip < 3 / 5 := by
  unfold bStrip
  norm_num

/-- Linear-sieve exact-formula domains for Theorem 2: for every level `θ ∈ [1/2, 3/5]`
(guaranteed universally by `theoremB_universal_ceiling`) and strip prime `x_q ∈ [b, a]`,
the upper-sieve parameter lies in `[3, 5]` and the lower-sieve parameter lies in `[2, 4]`. -/
theorem theorem2_sieve_domains (θ xq : ℚ)
    (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ ≤ 3 / 5)
    (hxq_lo : bStrip ≤ xq) (hxq_hi : xq ≤ aStrip) :
    3 ≤ θ / bStrip ∧ θ / bStrip ≤ 5 ∧
    2 ≤ (θ - xq) / bStrip ∧ (θ - xq) / bStrip ≤ 4 := by
  unfold bStrip aStrip at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Admissibility of `g = 0.21040` in Wu's shell double sieve and confirmation that prior
All-`a` caps (`25/192`, `1/12`) sit strictly below the `0.20912` baseline. -/
theorem theorem2_rough_chen_admissibility :
    5 * g21040 > 1 ∧
    4 * g21040 < 1 ∧
    2 * g21040 < 1 / 2 ∧
    (thetaDebit - g21040) / 2 < g21040 ∧
    (25 : ℚ) / 192 < g20912 ∧
    (1 : ℚ) / 12 < g20912 := by
  unfold g21040 g20912 thetaDebit
  norm_num

end RoughChen21040.CollarAndBarrier
