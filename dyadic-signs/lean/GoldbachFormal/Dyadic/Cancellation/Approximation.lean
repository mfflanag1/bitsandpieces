import GoldbachFormal.Dyadic.Cancellation.Transfer

/-!
# Rational approximation of an irrational frequency

Dirichlet's theorem supplies, for every cutoff `Q`, a reduced fraction `a/q` with
`q ≤ Q` and `|α - a/q| ≤ 1/((Q+1) q)`. For irrational `α` the denominator tends to
infinity with `Q`. A bound for the Selberg weighted sums that is uniform over all
frequencies near a fraction with large denominator therefore gives cancellation at
every irrational frequency and for every sufficiently large cutoff.
-/

open Finset Filter Real
open scoped Topology

namespace DyadicSign.PrimeRotation

/-- Rationals of bounded denominator stay a fixed distance from an irrational. -/
theorem exists_dist_rat_of_den_lt {α : ℝ} (hα : Irrational α) (q₀ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, r.den < q₀ → δ ≤ |α - r| := by
  induction q₀ with
  | zero => exact ⟨1, one_pos, fun r h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, one_pos, fun r h => absurd (Nat.lt_one_iff.mp h) r.den_pos.ne'⟩
    · have hirr : Irrational ((k:ℝ) * α) := hα.natCast_mul hk.ne'
      have hd : 0 < |(k:ℝ) * α - round ((k:ℝ) * α)| :=
        abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_int _))
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk
      refine ⟨min δ (|(k:ℝ) * α - round ((k:ℝ) * α)| / k), lt_min hδ (div_pos hd hk0),
        fun r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · exact (min_le_left _ _).trans (h r hlt)
      · refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ hk0]
        have h1 : |α - r| * k = |(α - r) * k| := by rw [abs_mul, abs_of_pos hk0]
        have h2 : (α - r) * k = (k:ℝ) * α - r.num := by
          rw [Rat.cast_def, heq]
          field_simp
        rw [h1, h2]
        exact round_le _ _

/-- Reduction of `SelbergCancellation` to a bound uniform in the frequency. The
cutoff `Q N` may be any sequence tending to infinity. -/
theorem selbergCancellation_of_uniform (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (α : ℝ) (r : ℚ),
      q₀ ≤ r.den → r.den ≤ Q N → |α - r| ≤ 1 / (((Q N : ℝ) + 1) * r.den) →
      ‖selbergSum (fun m => phase (α * m)) N‖ ≤ ε * (N * log N)) :
    SelbergCancellation := by
  intro α hα
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q₀, N₀, hunif⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hfar⟩ := exists_dist_rat_of_den_lt hα q₀
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hQ.eventually_ge_atTop (M + 1))
  refine ⟨max (max N₀ N₁) 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hQN : M + 1 ≤ Q N := hN₁ N hN1
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := Q N) (by omega)
  have hQpos : (0:ℝ) < (Q N : ℝ) + 1 := by positivity
  have hq : q₀ ≤ r.den := by
    by_contra hcon
    have h1 := hfar r (Nat.lt_of_not_ge hcon)
    have hden1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have h2 : |α - r| ≤ 1 / ((Q N : ℝ) + 1) :=
      hr.trans (one_div_le_one_div_of_le hQpos (le_mul_of_one_le_right hQpos.le hden1))
    have h3 : 1 / ((Q N : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hQpos]
      have hMQ : (M : ℝ) + 1 ≤ Q N := by exact_mod_cast hQN
      have h4 : 1 < δ * M := by
        have := (div_lt_iff₀ hδ).mp hM
        linarith [mul_comm (M : ℝ) δ]
      nlinarith
    linarith
  have hb := hunif N hN0 α r hq hden hr
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpos : 0 < (N : ℝ) * log N := mul_pos hNpos hlog
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_lt_iff₀ hpos]
  calc ‖selbergSum (fun m => phase (α * m)) N‖ ≤ ε / 2 * (N * log N) := hb
    _ < ε * (N * log N) := by nlinarith

end DyadicSign.PrimeRotation
