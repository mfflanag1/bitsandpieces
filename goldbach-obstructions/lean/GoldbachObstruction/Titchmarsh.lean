import GoldbachObstruction.EditCost
import Mathlib.NumberTheory.PrimeCounting

namespace GoldbachObstruction.EditCost

open Finset
private def tau (n : ℕ) : ℤ := n.divisors.card

def divisorSum (N : ℕ) (A : Finset ℕ) : ℤ := ∑ x ∈ A, ((N-x).divisors.card : ℤ)

def primeSquare (n : ℕ) : Prop := n.sqrt.Prime ∧ n.sqrt ^ 2 = n
instance (n : ℕ) : Decidable (primeSquare n) := by unfold primeSquare; infer_instance

private theorem prime_tau {n : ℕ} (hp : n.Prime) : tau n = 2 := by
  simp [tau, hp.divisors, hp.ne_one.symm]

private theorem pointwise {n : ℕ} (hn : 0 < n) :
    4 ≤ tau n + (if n.Prime then 2 else 0) + (if n=1 then 3 else 0) +
      (if primeSquare n then 1 else 0) := by
  by_cases h1 : n = 1
  · subst n; decide
  by_cases hp : n.Prime
  · rw [prime_tau hp]; split_ifs <;> omega
  obtain ⟨p,hp',q,rfl⟩ := Nat.exists_prime_and_dvd h1
  have p2 := hp'.two_le
  have q2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  have hpn : p < p*q := by nlinarith [Nat.mul_le_mul_left p q2]
  have hqn : q < p*q := by nlinarith [Nat.mul_le_mul_right q p2]
  have base : ({1,p,p*q} : Finset ℕ) ⊆ (p*q).divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [Nat.mem_divisors, Nat.ne_of_gt hn]
  by_cases eq : p=q
  · subst q
    have hs : primeSquare (p*p) := by simp [primeSquare,hp',pow_two]
    have hc := card_le_card base
    simp [show 1 ≠ p by omega, show 1 ≠ p*p by omega, hpn.ne] at hc
    simp only [tau, if_pos hs, if_neg hp, if_neg h1]
    omega
  · have hq : q ∈ (p*q).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hn.ne'⟩
    have hc := card_le_card (insert_subset hq base)
    simp [show 1 ≠ p by omega,show 1 ≠ p*q by omega,hpn.ne,
      show q ≠ 1 by omega,Ne.symm eq,hqn.ne] at hc
    unfold tau; split_ifs <;> omega

private theorem sum_indicator (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (k : ℤ) :
    (∑ x ∈ S, if p x then k else 0) = ((S.filter p).card : ℤ) * k := by
  rw [← sum_filter]; simp

theorem titchmarsh_shift {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card) :
    let U := P \ F
    let I := F \ P
    let H := U.filter (fun t => ¬ (N-t).Prime)
    divisorSum N F - divisorSum N P ≥ 2*((d N : ℤ) + b N U) - 3 -
      (I.filter (fun x => primeSquare (N-x))).card -
      ∑ t ∈ H, (((N-t).divisors.card : ℤ)-2) := by
  dsimp only
  let U := P \ F
  let I := F \ P
  let H := U.filter (fun t => ¬ (N-t).Prime)
  let V := U.filter (fun t => (N-t).Prime)
  let f := fun t : ℕ => tau (N-t)
  have ⟨hc1,hc2,hc3⟩ := change_count hN hP hF free size
  change V.card = _ at hc1
  change I.card = _ at hc2
  change (I.filter _).card ≤ _ at hc3
  have hH : H.card = h N U := rfl
  have unit : (I.filter (fun x => N-x=1)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have ax := hF x (mem_sdiff.mp (mem_filter.mp hx).1).1
    have ay := hF y (mem_sdiff.mp (mem_filter.mp hy).1).1
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have lower := sum_le_sum (s:=I) (fun x hx => pointwise (n:=N-x)
    (Nat.sub_pos_of_lt (hF x (mem_sdiff.mp hx).1).2))
  simp only [sum_add_distrib, sum_indicator, sum_const, nsmul_eq_mul] at lower
  have vu : (∑ x ∈ V, f x) + (∑ x ∈ H, f x) = ∑ x ∈ U, f x :=
    sum_filter_add_sum_filter_not _ _ _
  have vs : (∑ x ∈ V, f x) = (V.card : ℤ)*2 := by
    calc
      _ = ∑ _x ∈ V, (2:ℤ) := sum_congr rfl (fun x hx => prime_tau (mem_filter.mp hx).2)
      _ = _ := by simp
  have diff : divisorSum N F - divisorSum N P = (∑ x ∈ I, f x) - ∑ x ∈ U, f x := by
    have a := sum_sdiff (inter_subset_left (s₁:=F) (s₂:=P)) (f:=f)
    have b' := sum_sdiff (inter_subset_right (s₁:=F) (s₂:=P)) (f:=f)
    simp only [sdiff_inter_self_left, sdiff_inter_self_right] at a b'
    change (∑ x ∈ F, f x) - (∑ x ∈ P, f x) = _
    dsimp [I,U]; linarith
  rw [diff]
  change _ ≥ 2*((d N : ℤ)+ b N U)-3-_ - ∑ t ∈ H, (f t-2)
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  dsimp only [f, H, V, I, U] at *
  try push_cast at *
  omega


theorem square_reflections_le {N : ℕ} {I : Finset ℕ} (hi : ∀ x ∈ I, x < N) :
    (I.filter (fun x => primeSquare (N-x))).card ≤ N.sqrt.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn (fun x => (N-x).sqrt)
  · intro x hx
    have h := mem_filter.mp hx
    exact Nat.mem_primesLE.mpr ⟨Nat.sqrt_le_sqrt (Nat.sub_le _ _), h.2.1⟩
  · intro x hx y hy he
    have ax := mem_filter.mp hx
    have ay := mem_filter.mp hy
    have ex := ax.2.2
    have ey := ay.2.2
    change (N-x).sqrt = (N-y).sqrt at he
    rw [he] at ex
    have := hi x ax.1
    have := hi y ay.1
    omega

theorem minimum_edit_shift {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card)
    (minimal : (F \ P).card = d N) :
    divisorSum N F - divisorSum N P ≥ 2*(d N : ℤ) - 3 - N.sqrt.primeCounting := by
  have hc := (change_count hN hP hF free size).2.1
  have hb : b N (P \ F) = 0 := by omega
  have hh : h N (P \ F) = 0 := by omega
  have empty : ((P \ F).filter (fun t => ¬ (N-t).Prime)) = ∅ := card_eq_zero.mp hh
  have bound := titchmarsh_shift hN hP hF free size
  dsimp only at bound
  rw [hb, empty] at bound
  simp only [Nat.cast_zero, add_zero, sum_empty, sub_zero] at bound
  have sq := square_reflections_le (N:=N) (I:=F \ P)
    (fun x hx => (hF x (mem_sdiff.mp hx).1).2)
  omega

/-- Finite implication behind the paper's analytic corollary. The lower estimate
for the prime sum and the finite error budget are explicit hypotheses. -/
theorem budgeted_shift {N : ℕ} {P F : Finset ℕ} (hN : N % 2 = 0)
    (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (free : ∀ x ∈ F, N-x ∉ F) (size : F.card = P.card)
    {δ U M E : ℝ} (hδ : 0 ≤ δ) (hd : δ*U ≤ d N)
    (hcost : ((∑ t ∈ (P \ F).filter (fun t => ¬ (N-t).Prime),
      (((N-t).divisors.card : ℤ) - 2) : ℤ) : ℝ) ≤ (2-δ)*d N)
    (hmain : M-E ≤ (divisorSum N P : ℝ))
    (herr : 3 + (N.sqrt.primeCounting : ℝ) + E ≤ δ^2*U/2) :
    M + δ^2*U/2 ≤ (divisorSum N F : ℝ) := by
  have lb := titchmarsh_shift hN hP hF free size
  dsimp only at lb
  have sq := square_reflections_le (N:=N) (I:=F \ P)
    (fun x hx => (hF x (mem_sdiff.mp hx).1).2)
  have bound : 2*(d N : ℤ)-3-N.sqrt.primeCounting -
      (∑ t ∈ (P \ F).filter (fun t => ¬ (N-t).Prime), (((N-t).divisors.card : ℤ)-2))
      ≤ divisorSum N F - divisorSum N P := by omega
  have realBound := (Int.cast_le (R:=ℝ)).mpr bound
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at realBound
  nlinarith [mul_le_mul_of_nonneg_left hd hδ]

end GoldbachObstruction.EditCost

