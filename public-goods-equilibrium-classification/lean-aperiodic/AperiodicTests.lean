import Neutral
import Aperiodic

namespace CofiniteGoods

/-- Three bit tests for the unwanted counts 0, 2 and 3. The extra padding
may compensate for any prescribed nonnegative constant bias. -/
theorem simultaneous_three_tests (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T) (bias : ℕ) :
    ∃ p0 p2 p3, ∀ k≤3,
      (T (bias+(p0+k)) = false ∧ T (bias+(p2+k)) = false ∧ T (bias+(p3+k)) = false) ↔ k=1 := by
  obtain ⟨c0,hc0,h01,h00⟩ := shifted_exact_one_test T h 0 bias (by decide)
  obtain ⟨c2,hc2,h21,h22⟩ := shifted_exact_one_test T h 2 bias (by decide)
  obtain ⟨c3,hc3,h31,h33⟩ := shifted_exact_one_test T h 3 bias (by decide)
  refine ⟨c0-bias,c2-bias,c3-bias,fun k hk => ?_⟩
  have hx (c : ℕ) (hc : bias≤c) : bias+(c-bias+k)=c+k := by omega
  rw [hx _ hc0,hx _ hc2,hx _ hc3]
  interval_cases k <;> simp_all

theorem aperiodic_neutral_and_tests (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T) :
    ∃ b L, 0<b ∧ NeutralSamples T b L ∧ ∃ p0 p2 p3, ∀ k≤3,
      (T (bonus (T 0) b+(p0+k)) = false ∧ T (bonus (T 0) b+(p2+k)) = false ∧
        T (bonus (T 0) b+(p3+k)) = false) ↔ k=1 := by
  obtain ⟨b,L,hb,hd,hL,hR⟩ := aperiodic_neutral_samples T h
  exact ⟨b,L,hb,⟨hd,hL,hR⟩,simultaneous_three_tests T h (bonus (T 0) b)⟩

theorem leading_zero_implication_check (T : ℕ → Bool) (b L : ℕ)
    (h : NeutralSamples T b L) (h0 : T 0=false) (x y : Bool) :
    T (bonus x b+bonus y L) = false ↔ (x = true → y = true) := by
  have hb : T b = true := by
    cases hT : T b
    · exact (h.different (hT.trans h0.symm)).elim
    · rfl
  have hL : T L = false := h.left.trans h0
  have hR : T (b+L)=false := by rw [Nat.add_comm,h.right,h0]
  cases x <;> cases y <;> simp [bonus,h0,hb,hL,hR]

end CofiniteGoods
#print axioms CofiniteGoods.simultaneous_three_tests
#print axioms CofiniteGoods.aperiodic_neutral_and_tests
#print axioms CofiniteGoods.leading_zero_implication_check
