import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace OnlinePropOne
open Real
open scoped Classical

abbrev Agent := Fin 2
abbrev Pair := Agent → ℝ

noncomputable def lambda : ℝ := Real.log 3
noncomputable def rho : ℝ := Real.log (3/2) / lambda
noncomputable def beta : ℝ := 1-rho

theorem lambda_pos : 0<lambda := Real.log_pos (by norm_num)

theorem rho_pos : 0<rho := div_pos (Real.log_pos (by norm_num)) lambda_pos

theorem lambda_mul_rho : lambda*rho=Real.log (3/2) := by
  unfold rho
  field_simp [lambda_pos.ne']

theorem exp_rho : Real.exp (lambda*rho) = 3/2 := by
  rw [lambda_mul_rho,Real.exp_log (by norm_num)]

theorem exp_beta : Real.exp (-lambda*beta) = 1/2 := by
  have h : -lambda*beta=lambda*rho-lambda := by unfold beta; ring
  rw [h,Real.exp_sub,exp_rho]
  unfold lambda
  rw [Real.exp_log (by norm_num)]
  norm_num

theorem rho_lt_one : rho<1 := by
  have h : lambda*rho < lambda*1 := by
    rw [mul_one,lambda_mul_rho]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact lt_of_mul_lt_mul_left h lambda_pos.le

theorem beta_pos : 0<beta := sub_pos.mpr rho_lt_one

theorem exp_chord (c z : ℝ) (h0 : 0≤z) (h1 : z≤1) :
    Real.exp (c*z) ≤ (1-z) + z*Real.exp c := by
  have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ c)
    (sub_nonneg.mpr h1) h0 (by ring : 1-z+z=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hh
  simpa [mul_comm c z] using hh

theorem average_multiplier (z : ℝ) (h0 : 0≤z) (h1 : z≤1) :
    Real.exp (lambda*rho*z) + Real.exp (-lambda*beta*z) ≤ 2 := by
  have hR := exp_chord (lambda*rho) z h0 h1
  have hB := exp_chord (-lambda*beta) z h0 h1
  rw [exp_rho] at hR
  rw [exp_beta] at hB
  linarith

noncomputable def charge (s : ℝ) : ℝ := Real.exp (-lambda*s)
noncomputable def potential (s : Pair) : ℝ := charge (s 0)+charge (s 1)

noncomputable def nextSlack (s z : Pair) (a i : Agent) : ℝ :=
  if i=a then s i+beta*z i else s i-rho*z i

noncomputable def chooseRecipient (s z : Pair) : Agent :=
  if potential (nextSlack s z 0) ≤ potential (nextSlack s z 1) then 0 else 1

theorem initial_potential : potential (fun _ => beta) = 1 := by
  unfold potential charge
  rw [exp_beta]
  norm_num

theorem potential_pair_bound (s z : Pair) (h0 : ∀ i, 0≤z i) (h1 : ∀ i, z i≤1) :
    potential (nextSlack s z 0) + potential (nextSlack s z 1) ≤ 2*potential s := by
  have hx (i : Agent) := mul_le_mul_of_nonneg_left (average_multiplier (z i) (h0 i) (h1 i))
    (Real.exp_pos (-lambda*s i)).le
  have hStep₁ (i : Agent) : charge (s i+beta*z i) =
      charge (s i)*Real.exp (-lambda*beta*z i) := by
    unfold charge
    rw [←Real.exp_add]
    congr 1
    ring
  have hStep₂ (i : Agent) : charge (s i-rho*z i) =
      charge (s i)*Real.exp (lambda*rho*z i) := by
    unfold charge
    rw [←Real.exp_add]
    congr 1
    ring
  have hd01 : (0:Agent)≠1 := by decide
  have hd10 : (1:Agent)≠0 := by decide
  simp [potential,nextSlack,hd01,hd10,hStep₁,hStep₂]
  unfold charge
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [neg_mul, mul_add] at hx0 hx1 ⊢
  linarith only [hx0,hx1]

theorem choose_potential_le (s z : Pair) (h0 : ∀ i, 0≤z i) (h1 : ∀ i, z i≤1) :
    potential (nextSlack s z (chooseRecipient s z)) ≤ potential s := by
  have h := potential_pair_bound s z h0 h1
  unfold chooseRecipient
  split <;> linarith

theorem slack_nonnegative (s : Pair) (h : potential s≤1) (i : Agent) : 0≤s i := by
  have hp (j : Agent) : 0 < charge (s j) := Real.exp_pos _
  have h0 : charge (s 0) ≤ 1 := by
    unfold potential at h
    linarith [hp 1]
  have h1 : charge (s 1) ≤ 1 := by
    unfold potential at h
    linarith [hp 0]
  have hh : charge (s i)≤1 := by fin_cases i <;> assumption
  change Real.exp (-lambda*s i)≤1 at hh
  have hsgn : -lambda*s i ≤ 0 := Real.exp_le_one_iff.mp hh
  exact nonneg_of_mul_nonneg_left (by linarith only [hsgn]) lambda_pos

end OnlinePropOne
#print axioms OnlinePropOne.average_multiplier
#print axioms OnlinePropOne.choose_potential_le
#print axioms OnlinePropOne.slack_nonnegative
