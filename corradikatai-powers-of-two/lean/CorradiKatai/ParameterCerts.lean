import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Exact Parameter Certificates for Regimes I, II, III, and III-Bilin

Formalizes exact rational (and real `g_lo`) certificates for all four parameter regimes
of Theorems 2 and 3 in
*Unconditional, Self-Contained Finite-Range Divisor-Graph Trace Bounds
and Effective Polynomial Corrádi–Kátai Estimates at 2^k*:

- `regimeI`: Fixed symmetric baseline (`γ_gr / 2 = 2.5000 × 10⁻⁷`, `R_coeff = 388`, `A_rad > 1.99975`)
- `regimeII`: Asymmetric `θ/2` regime (`γ_gr / 2 = 1.4750 × 10⁻⁵`, `R_coeff > 37`, `A_rad > 1.99685`)
- `regimeIII`: Headline Sharp `1/9` regime (Theorem 2: `γ_gr / 2 = 6.2500 × 10⁻⁵`,
  `R_coeff > 17`, `A_rad = 1.996634 > 1.99663`, `1 - 60 z_1 > 0.7070`, `< 3/4`)
- `regimeIIIBilin`: `FC-Bilin` regime (Theorem 3(2): `κ_Z = 2.41 × 10⁻⁴ ≥ 2 γ_gr`,
  `(5/3) γ_gr - κ_Z ≤ -(1/3) γ_gr`, `U`-exponent `γ_gr / 6 = 2.0000 × 10⁻⁵`,
  saving `γ_gr / 12 = 1.0000 × 10⁻⁵`, `A_rad = 1.996598125`)
-/

namespace CorradiKatai
namespace ParameterCerts

/-- Rational parameter tuple specifying a graph-trace and analytic-centering regime. -/
structure RegimeParams where
  eps : ℚ
  eta : ℚ
  gamma_gr : ℚ
  c_tr : ℚ
  kappa_Z : ℚ
  theta_cut : ℚ
  alpha_in : ℚ
  kappa_mul : ℚ
  rho : ℚ
  sharp : Bool

/-- Good-edge saving `δ_good`: sharp `(1/4)(ε - η) - η` vs unsharpened `(1/8)(ε - η) - η`. -/
def RegimeParams.delta_good (p : RegimeParams) : ℚ :=
  if p.sharp then (1 / 4 : ℚ) * (p.eps - p.eta) - p.eta
  else (1 / 8 : ℚ) * (p.eps - p.eta) - p.eta

/-- Return coefficient `R_coeff = κ η (1 - θ_cut) - 12 - 11 δ_good - (5/2)(ε - η)`. -/
def RegimeParams.R_coeff (p : RegimeParams) : ℚ :=
  p.kappa_mul * (1 - p.theta_cut) - 12 - 11 * p.delta_good - (5 / 2 : ℚ) * (p.eps - p.eta)

/-- Centering exponent `z = (15/4) ε + 3 κ_Z`. -/
def RegimeParams.z (p : RegimeParams) : ℚ :=
  (15 / 4 : ℚ) * p.eps + 3 * p.kappa_Z

/-- Safety-inflated exponent `z₁ = (1001 / 1000) z`. -/
def RegimeParams.z1 (p : RegimeParams) : ℚ :=
  (1001 / 1000 : ℚ) * p.z

/-- Effective `FC-Rad` radical-exponent threshold `A_rad = 2 - 2η - ((19/4)ε + 4κ_Z) / 2`. -/
def RegimeParams.A_rad (p : RegimeParams) : ℚ :=
  2 - 2 * p.eta - ((19 / 4 : ℚ) * p.eps + 4 * p.kappa_Z) / 2

/-- Exceptional-set exponent `1 - 60 z₁`. -/
def RegimeParams.exc_exp (p : RegimeParams) : ℚ :=
  1 - 60 * p.z1

/-- Full rational admissibility predicate combining eqs. (1.1), (3.9), (3.10), and (3.11). -/
def RegimeParams.ValidRational (p : RegimeParams) : Prop :=
  0 < p.eta ∧ p.eta < p.eps ∧ p.eps < 1 / 100 ∧
  8 * p.eps < p.rho ∧ p.rho < 1 / 10 ∧
  (1 - 4 * p.rho) / 8 > 2 * p.eps ∧
  1 - 8 * p.rho > 2 * p.eps ∧
  (if p.theta_cut > 0 then 0 ≤ p.alpha_in ∧ p.alpha_in < p.theta_cut ∧ p.theta_cut < 1 else True) ∧
  (if p.sharp then 0 < p.gamma_gr ∧ p.gamma_gr < p.c_tr ∧ p.c_tr < p.delta_good
   else 0 < p.gamma_gr ∧ 2 * p.gamma_gr = p.c_tr ∧ p.c_tr < p.delta_good / 2) ∧
  p.R_coeff > 0 ∧
  p.kappa_Z > p.gamma_gr ∧
  p.z1 < (1 - p.eps) / 200 ∧
  p.z1 < 1 / 200 ∧
  p.z1 < (1 - p.eps) / 60 ∧
  6 * p.z1 < 2 / 50 ∧
  80 * p.z1 < 1 / 2 ∧
  200 * p.z1 < 2 ∧
  33 * p.z1 < 48 / 100 ∧
  1 - 3 * p.eps - 2 * p.kappa_Z > 99 / 100 ∧
  p.exc_exp > 40 * p.z1

/-- Regime I: Fixed symmetric baseline (`γ_gr / 2 = 2.5000 × 10⁻⁷`). -/
def regimeI : RegimeParams where
  eps := 1 / 10000
  eta := 1 / 1000000
  gamma_gr := 5 / 10000000
  c_tr := 1 / 1000000
  kappa_Z := 51 / 100000000
  theta_cut := 0
  alpha_in := 85 / 100
  kappa_mul := 400
  rho := 1 / 20
  sharp := false

/-- Regime II: Asymmetric `θ/2` regime (`γ_gr / 2 = 1.4750 × 10⁻⁵`). -/
def regimeII : RegimeParams where
  eps := 127 / 100000
  eta := 305 / 10000000
  gamma_gr := 295 / 10000000
  c_tr := 590 / 10000000
  kappa_Z := 300 / 10000000
  theta_cut := 995 / 1000
  alpha_in := 9948 / 10000
  kappa_mul := 10000
  rho := 1 / 20
  sharp := false

/-- Regime III: Headline Sharp `1/9` regime (Theorem 2, `γ_gr / 2 = 6.2500 × 10⁻⁵`). -/
def regimeIII : RegimeParams where
  eps := 120 / 100000
  eta := 132 / 1000000
  gamma_gr := 125 / 1000000
  c_tr := 130 / 1000000
  kappa_Z := 126 / 1000000
  theta_cut := 996 / 1000
  alpha_in := 9955 / 10000
  kappa_mul := 7500
  rho := 1 / 20
  sharp := true

/-- Regime III-Bilin: Bilinear regime with `κ_Z ≥ 2 γ_gr` (Theorem 3(2),
`U`-exponent `2.0000 × 10⁻⁵`, saving `1.0000 × 10⁻⁵`). -/
def regimeIIIBilin : RegimeParams where
  eps := 1125 / 1000000
  eta := 124 / 1000000
  gamma_gr := 120 / 1000000
  c_tr := 123 / 1000000
  kappa_Z := 241 / 1000000
  theta_cut := 9965 / 10000
  alpha_in := 9960 / 10000
  kappa_mul := 8000
  rho := 1 / 20
  sharp := true

theorem regimeI_valid : regimeI.ValidRational := by
  unfold RegimeParams.ValidRational RegimeParams.R_coeff RegimeParams.delta_good
    RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeI
  norm_num

theorem regimeII_valid : regimeII.ValidRational := by
  unfold RegimeParams.ValidRational RegimeParams.R_coeff RegimeParams.delta_good
    RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeII
  norm_num

theorem regimeIII_valid : regimeIII.ValidRational := by
  unfold RegimeParams.ValidRational RegimeParams.R_coeff RegimeParams.delta_good
    RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeIII
  norm_num

theorem regimeIIIBilin_valid : regimeIIIBilin.ValidRational := by
  unfold RegimeParams.ValidRational RegimeParams.R_coeff RegimeParams.delta_good
    RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeIIIBilin
  norm_num

/-- Headline Theorem 2 rational certificates for Regime III:
`γ_gr / 2 = 6.25 × 10⁻⁵`, `FC-Linear` rate `γ_gr / 4 = 3.125 × 10⁻⁵`,
`R_coeff > 17.99`, `A_rad = 1.996634 > 1.99663`, and `0.7070 < exc_exp < 3/4`
(justifying automatic absorption of the scale-`Q₂` Landau–Page modulus in Theorem 3(4)). -/
theorem regimeIII_headline_certs :
    regimeIII.gamma_gr / 2 = 625 / 10000000 ∧
    regimeIII.gamma_gr / 4 = 3125 / 100000000 ∧
    regimeIII.R_coeff > 1799 / 100 ∧
    regimeIII.A_rad = 1996634 / 1000000 ∧
    regimeIII.A_rad > 199663 / 100000 ∧
    regimeIII.exc_exp > 7070 / 10000 ∧
    regimeIII.exc_exp < 3 / 4 := by
  unfold RegimeParams.R_coeff RegimeParams.delta_good RegimeParams.A_rad
    RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeIII
  norm_num

/-- Headline Theorem 3(2) (`FC-Bilin`) certificates for Regime III-Bilin:
`κ_Z ≥ 2 γ_gr`, off-diagonal `Prop. Z` exponent `(5/3) γ_gr - κ_Z ≤ -(1/3) γ_gr`,
height `U`-exponent `γ_gr / 6 = 2 × 10⁻⁵`, saving `γ_gr / 12 = 1 × 10⁻⁵`,
`R_coeff > 15.99`, and `A_rad = 15972785 / 8000000 > 1.996598`. -/
theorem regimeIIIBilin_headline_certs :
    regimeIIIBilin.kappa_Z ≥ 2 * regimeIIIBilin.gamma_gr ∧
    (5 / 3 : ℚ) * regimeIIIBilin.gamma_gr - regimeIIIBilin.kappa_Z ≤
      -(regimeIIIBilin.gamma_gr / 3) ∧
    regimeIIIBilin.gamma_gr / 6 = 2 / 100000 ∧
    regimeIIIBilin.gamma_gr / 12 = 1 / 100000 ∧
    regimeIIIBilin.R_coeff > 1599 / 100 ∧
    regimeIIIBilin.A_rad = 15972785 / 8000000 ∧
    regimeIIIBilin.A_rad > 1996598 / 1000000 := by
  unfold RegimeParams.R_coeff RegimeParams.delta_good RegimeParams.A_rad regimeIIIBilin
  norm_num

/-- Additional `A_rad` and `exc_exp` certificates for Regimes I and II.
Note that for Regime I, `1 - 60 z₁ = 0.9773856082... > 0.97738`. -/
theorem regimeI_II_thresholds :
    regimeI.gamma_gr / 2 = 25 / 100000000 ∧
    regimeI.A_rad > 199975 / 100000 ∧
    regimeI.exc_exp > 97738 / 100000 ∧
    regimeI.exc_exp > 3 / 4 ∧
    regimeII.gamma_gr / 2 = 1475 / 100000000 ∧
    regimeII.A_rad > 199685 / 100000 ∧
    regimeII.exc_exp > 7085 / 10000 := by
  unfold RegimeParams.A_rad RegimeParams.exc_exp RegimeParams.z1 RegimeParams.z regimeI regimeII
  norm_num

/-- Real Rankin–Chernoff lower-tail rate function `g_lo(α) = α + (1 - α) log(1 - α)`. -/
noncomputable def gLo (α : ℝ) : ℝ :=
  α + (1 - α) * Real.log (1 - α)

/-- Helper: if `0 < u` and `u ^ q < (2.7182818283 : ℝ) ^ p`, then `Real.log u < p / q`. -/
private lemma log_lt_div_of_pow_lt {u : ℝ} (hu : 0 < u) {p q : ℕ} (hq : 0 < q)
    (h : u ^ q < (2.7182818283 : ℝ) ^ p) :
    Real.log u < (p : ℝ) / (q : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : u ^ q < Real.exp (p : ℝ) := by
    have hpow : (2.7182818283 : ℝ) ^ p ≤ (Real.exp 1) ^ p :=
      pow_le_pow_left₀ (by norm_num) he.le p
    rw [← Real.exp_nat_mul, mul_one] at hpow
    exact lt_of_lt_of_le h hpow
  have hlog : Real.log (u ^ q) < (p : ℝ) := by
    rw [← Real.log_exp (p : ℝ)]
    exact Real.log_lt_log (pow_pos hu q) hlt
  rw [Real.log_pow] at hlog
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rwa [lt_div_iff₀ hq_pos, mul_comm]

/-- Lemma 3.2 Raw Lower Bound `g_lo(α_in) * η > γ_gr` certified in `ℝ` for ALL FOUR regimes. -/
theorem raw_lower_bound_all_regimes :
    gLo (regimeI.alpha_in : ℝ) * (regimeI.eta : ℝ) > (regimeI.gamma_gr : ℝ) ∧
    gLo (regimeII.alpha_in : ℝ) * (regimeII.eta : ℝ) > (regimeII.gamma_gr : ℝ) ∧
    gLo (regimeIII.alpha_in : ℝ) * (regimeIII.eta : ℝ) > (regimeIII.gamma_gr : ℝ) ∧
    gLo (regimeIIIBilin.alpha_in : ℝ) * (regimeIIIBilin.eta : ℝ) > (regimeIIIBilin.gamma_gr : ℝ) := by
  have hlog1 : Real.log ((20 : ℝ) / 3) < 2 := by
    have := log_lt_div_of_pow_lt (u := (20 : ℝ) / 3) (by norm_num) (p := 2) (q := 1) (by norm_num)
      (by norm_num)
    simpa using this
  have hlog2 : Real.log ((2500 : ℝ) / 13) < (79 : ℝ) / 15 := by
    exact log_lt_div_of_pow_lt (u := (2500 : ℝ) / 13) (by norm_num) (p := 79) (q := 15) (by norm_num)
      (by norm_num)
  have hlog3 : Real.log ((2000 : ℝ) / 9) < 6 := by
    have := log_lt_div_of_pow_lt (u := (2000 : ℝ) / 9) (by norm_num) (p := 6) (q := 1) (by norm_num)
      (by norm_num)
    simpa using this
  have hlog4 : Real.log (250 : ℝ) < 6 := by
    have := log_lt_div_of_pow_lt (u := (250 : ℝ)) (by norm_num) (p := 6) (q := 1) (by norm_num)
      (by norm_num)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gLo regimeI
    push_cast
    have hinv : Real.log (1 - (85 : ℝ) / 100) = -Real.log ((20 : ℝ) / 3) := by
      rw [show (1 - (85 : ℝ) / 100) = ((20 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]; linarith
  · unfold gLo regimeII
    push_cast
    have hinv : Real.log (1 - (9948 : ℝ) / 10000) = -Real.log ((2500 : ℝ) / 13) := by
      rw [show (1 - (9948 : ℝ) / 10000) = ((2500 : ℝ) / 13)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]; linarith
  · unfold gLo regimeIII
    push_cast
    have hinv : Real.log (1 - (9955 : ℝ) / 10000) = -Real.log ((2000 : ℝ) / 9) := by
      rw [show (1 - (9955 : ℝ) / 10000) = ((2000 : ℝ) / 9)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]; linarith
  · unfold gLo regimeIIIBilin
    push_cast
    have hinv : Real.log (1 - (9960 : ℝ) / 10000) = -Real.log (250 : ℝ) := by
      rw [show (1 - (9960 : ℝ) / 10000) = (250 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]; linarith

end ParameterCerts
end CorradiKatai
