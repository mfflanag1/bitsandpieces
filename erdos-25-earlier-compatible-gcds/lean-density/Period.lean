import Moment

open scoped BigOperators
namespace EarlierGCD
open Classical

noncomputable def residueSet (L q a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter fun n => n ≡ a [MOD q]

theorem mem_residueSet {L q a n : ℕ} :
    n ∈ residueSet L q a ↔ n < L ∧ n ≡ a [MOD q] := by
  classical
  simp [residueSet]

theorem residueSet_card (L q a : ℕ) (hq : 0 < q) (hD : q ∣ L) :
    (residueSet L q a).card = L/q := by
  classical
  let r := a % q
  have hr : r < q := Nat.mod_lt _ hq
  have hL : q*(L/q) = L := Nat.mul_div_cancel' hD
  rw [← Finset.card_range (L/q)]
  refine Finset.card_nbij' (fun n => n/q) (fun t => r+q*t) ?_ ?_ ?_ ?_
  · intro n hn
    have h := (mem_residueSet.mp hn).1
    rw [Finset.mem_coe,Finset.mem_range]
    by_contra! hh
    have hM := Nat.mul_le_mul_left q hh
    rw [hL] at hM
    exact (not_le_of_gt h) (hM.trans (Nat.mul_div_le n q))
  · intro t ht
    rw [Finset.mem_coe,Finset.mem_range] at ht
    apply mem_residueSet.mpr
    constructor
    · have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at h
      change r + q*t < L
      omega
    · change (r+q*t)%q = a%q
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      exact Nat.mod_mod _ _
  · intro n hn
    have hm := (mem_residueSet.mp hn).2
    change n % q = a % q at hm
    change r+q*(n/q) = n
    rw [show r = n%q from hm.symm]
    exact Nat.mod_add_div n q
  · intro t _
    change (r+q*t)/q = t
    rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hr,zero_add]

theorem pair_eq_residueSet {L q r a b c : ℕ}
    (hc : c ≡ a [MOD q] ∧ c ≡ b [MOD r]) :
    residueSet L q a ∩ residueSet L r b = residueSet L (Nat.lcm q r) c := by
  classical
  ext n
  simp only [Finset.mem_inter,mem_residueSet]
  constructor
  · rintro ⟨⟨hn,ha⟩,_,hb⟩
    exact ⟨hn,Nat.mod_lcm (ha.trans hc.1.symm) (hb.trans hc.2.symm)⟩
  · rintro ⟨hn,he⟩
    exact ⟨⟨hn,(he.of_dvd (Nat.dvd_lcm_left q r)).trans hc.1⟩,
      hn,(he.of_dvd (Nat.dvd_lcm_right q r)).trans hc.2⟩

theorem pair_mul_card (L q r a b : ℕ) (hq : 0 < q) (hr : 0 < r) (hDq : q ∣ L) (hDr : r ∣ L) :
    q*r*(residueSet L q a ∩ residueSet L r b).card =
      L*(if Compatible q a r b then Nat.gcd q r else 0) := by
  classical
  by_cases h : Compatible q a r b
  · obtain ⟨c,hc⟩ := compatible_iff_joint.mp h
    rw [pair_eq_residueSet hc, residueSet_card L _ _ (Nat.lcm_pos hq hr) (Nat.lcm_dvd hDq hDr),
      if_pos h, ← Nat.gcd_mul_lcm q r]
    have hd : Nat.lcm q r * (L/Nat.lcm q r) = L := Nat.mul_div_cancel' (Nat.lcm_dvd hDq hDr)
    calc
      _ = Nat.gcd q r * (Nat.lcm q r * (L / Nat.lcm q r)) := by ring
      _ = _ := by rw [hd,mul_comm]
  · have he : residueSet L q a ∩ residueSet L r b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hn
      exact h (compatible_iff_joint.mpr ⟨n,(mem_residueSet.mp ha).2,(mem_residueSet.mp hb).2⟩)
    simp [h,he]


noncomputable def term (q a : ℕ → ℕ) (X i n : ℕ) : ℕ :=
  if n ≡ a i [MOD q i] then q i*(hits q a X i).card else 0

noncomputable def cycleSum (q a : ℕ → ℕ) (X N n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, term q a X i n

private theorem sum_const_indicator (L : ℕ) (P : ℕ → Prop) [DecidablePred P] (v : ℕ) :
    (∑ n ∈ Finset.range L, if P n then v else 0) = ((Finset.range L).filter P).card * v := by
  rw [← Finset.sum_filter]
  simp

theorem term_sum (q a : ℕ → ℕ) (X L i : ℕ) (hq : 0 < q i) (hD : q i ∣ L) :
    (∑ n ∈ Finset.range L, term q a X i n) = L*(hits q a X i).card := by
  unfold term
  classical
  rw [sum_const_indicator]
  change (residueSet L (q i) (a i)).card * (q i*(hits q a X i).card) = _
  rw [residueSet_card _ _ _ hq hD, ← mul_assoc, mul_comm (L/q i) (q i), Nat.mul_div_cancel' hD]

theorem term_pair_sum (q a : ℕ → ℕ) (X L i j : ℕ) (hqi : 0 < q i) (hqj : 0 < q j)
    (hDi : q i ∣ L) (hDj : q j ∣ L) :
    (∑ n ∈ Finset.range L, term q a X i n * term q a X j n) =
      L*overlap q a i j*(hits q a X i).card*(hits q a X j).card := by
  classical
  let P := fun n => n ≡ a i [MOD q i] ∧ n ≡ a j [MOD q j]
  let w := fun k => (hits q a X k).card
  have hE : ((Finset.range L).filter P) = residueSet L (q i) (a i) ∩ residueSet L (q j) (a j) := by
    ext n
    simp only [P,Finset.mem_filter,Finset.mem_range,Finset.mem_inter,mem_residueSet]
    tauto
  calc
    _ = ∑ n ∈ Finset.range L, if P n then (q i*q j)*(w i*w j) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hi : n ≡ a i [MOD q i] <;> by_cases hj : n ≡ a j [MOD q j]
      all_goals simp [term,P,hi,hj,w]; try ring
    _ = _ := by
      rw [sum_const_indicator,hE]
      have h := pair_mul_card L (q i) (q j) (a i) (a j) hqi hqj hDi hDj
      change q i*q j*(_ : ℕ) = L*overlap q a i j at h
      calc
        _ = (q i*q j*(_ : ℕ))*(w i*w j) := by ring
        _ = _ := by rw [h]; dsimp [w]; ring

theorem cycle_sum_first (q a : ℕ → ℕ) (X L N : ℕ)
    (hq : ∀ i < N, 0 < q i) (hD : ∀ i < N, q i ∣ L) :
    (∑ n ∈ Finset.range L, cycleSum q a X N n) = L*mass q a X N := by
  unfold cycleSum mass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact term_sum q a X L i (hq i hi') (hD i hi')

theorem overlap_diag (q a : ℕ → ℕ) (i : ℕ) :
    overlap q a i i = q i := by
  classical
  unfold overlap Compatible
  simp

theorem cycle_sum_second (q a : ℕ → ℕ) (X L N : ℕ)
    (hq : ∀ i < N, 0 < q i) (hD : ∀ i < N, q i ∣ L) :
    (∑ n ∈ Finset.range L, (cycleSum q a X N n)^2) = L*energy q a X N := by
  induction N with
  | zero => simp [cycleSum,energy]
  | succ N ih =>
    have hN := Nat.lt_succ_self N
    have hs := ih (fun i hi => hq i (hi.trans hN)) (fun i hi => hD i (hi.trans hN))
    have hd := term_pair_sum q a X L N N (hq N hN) (hq N hN) (hD N hN) (hD N hN)
    rw [overlap_diag] at hd
    have hCross : (∑ n ∈ Finset.range L, term q a X N n * cycleSum q a X N n) =
        L*(hits q a X N).card*
          ∑ j ∈ Finset.range N, overlap q a N j * (hits q a X j).card := by
      unfold cycleSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := (Finset.mem_range.mp hj).trans hN
      rw [term_pair_sum q a X L N j (hq N hN) (hq j hj') (hD N hN) (hD j hj')]
      ring
    calc
      _ = ∑ n ∈ Finset.range L, ((cycleSum q a X N n)^2 +
            (term q a X N n * term q a X N n +
            2*(term q a X N n * cycleSum q a X N n))) := by
        apply Finset.sum_congr rfl
        intro n _
        unfold cycleSum
        rw [Finset.sum_range_succ]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hd, hCross]
        simp only [energy,Finset.sum_range_succ]
        ring


noncomputable def footprint (q a : ℕ → ℕ) (L N : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun n => ∃ i < N, n ≡ a i [MOD q i]

def period (q : ℕ → ℕ) (N : ℕ) : ℕ := ∏ i ∈ Finset.range N, q i

theorem period_pos (q : ℕ → ℕ) (N : ℕ) (hq : ∀ i < N, 0 < q i) : 0 < period q N :=
  Finset.prod_pos fun _ hi => hq _ (Finset.mem_range.mp hi)

theorem dvd_period (q : ℕ → ℕ) (N i : ℕ) (hi : i < N) : q i ∣ period q N :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)

/-- Finite cutoff bound with its actual periodic union fraction, not an
assumed CRT moment or arbitrary bound on a mass parameter. -/
theorem finite_periodic_bounds (q a : ℕ → ℕ) (X N K L : ℕ)
    (hX : 0 < X) (hL : 0 < L) (hq : ∀ j, 0 < q j)
    (hK : ∀ i < N, (earlierGCD q a i).card ≤ K) (hD : ∀ i < N, q i ∣ L) :
    let α : ℝ := (deleted q a X N).card / (X : ℝ)
    let β : ℝ := (footprint q a L N).card / (L : ℝ)
    α ≤ (2*(K : ℝ)+2)*β ∧
      (β < 1 → α ≤ (2*(K : ℝ)+1)*β/(1-β)) := by
  classical
  dsimp
  let β : ℝ := (footprint q a L N).card / (L : ℝ)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  apply finite_bounds_from_cauchy q a X N K hX hq hK β hβ
  have hU : footprint q a L N ⊆ Finset.range L := Finset.filter_subset _ _
  apply finite_support_cauchy L hL _ hU (fun n => (cycleSum q a X N n : ℝ))
  · intro n hn hOutside
    have hf : ∀ i < N, ¬ n ≡ a i [MOD q i] := by
      intro i hi hc
      exact hOutside (Finset.mem_filter.mpr ⟨hn,i,hi,hc⟩)
    norm_cast
    unfold cycleSum
    apply Finset.sum_eq_zero
    intro i hi
    simp [term,hf i (Finset.mem_range.mp hi)]
  · exact_mod_cast cycle_sum_first q a X L N (fun i _ => hq i) hD
  · exact_mod_cast cycle_sum_second q a X L N (fun i _ => hq i) hD

theorem finite_bounds (q a : ℕ → ℕ) (X N K : ℕ) (hX : 0 < X)
    (hq : ∀ j, 0 < q j) (hK : ∀ i < N, (earlierGCD q a i).card ≤ K) :
    let α : ℝ := (deleted q a X N).card / (X : ℝ)
    let β : ℝ := (footprint q a (period q N) N).card / (period q N : ℝ)
    α ≤ (2*(K : ℝ)+2)*β ∧
      (β < 1 → α ≤ (2*(K : ℝ)+1)*β/(1-β)) :=
  finite_periodic_bounds q a X N K _ hX (period_pos q N fun i _ => hq i) hq hK
    (fun i hi => dvd_period q N i hi)

end EarlierGCD

#print axioms EarlierGCD.residueSet_card
#print axioms EarlierGCD.pair_mul_card
#print axioms EarlierGCD.cycle_sum_first
#print axioms EarlierGCD.cycle_sum_second
#print axioms EarlierGCD.finite_periodic_bounds
#print axioms EarlierGCD.finite_bounds

