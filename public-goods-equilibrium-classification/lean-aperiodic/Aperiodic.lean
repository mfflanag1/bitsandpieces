import Mathlib.Tactic

namespace CofiniteGoods
open scoped Classical BigOperators

def EventuallyPeriodic (T : ℕ → Bool) : Prop :=
  ∃ d, 0<d ∧ ∃ N, ∀ n≥N, T (n+d) = T n

theorem eventually_constant_periodic (T : ℕ → Bool) (B : Bool) (N : ℕ)
    (h : ∀ n≥N, T n=B) : EventuallyPeriodic T :=
  ⟨1,by decide,N,fun n hn => (h (n+1) (by omega)).trans (h n hn).symm⟩

theorem arbitrarily_large_bit (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T)
    (b : Bool) (N : ℕ) : ∃ m≥N, T m=b := by
  by_contra hn
  push Not at hn
  have he (m : ℕ) (hm : N≤m) : T m = !b := by
    have hne := hn m hm
    cases hb : b <;> cases ht : T m <;> simp_all
  exact h (eventually_constant_periodic T (!b) N he)

theorem eventually_periodic_of_difference_closed (T : ℕ → Bool)
    (closed : ∀ u v, v≤u → T u=T 0 → T v=T 0 → T (u-v)=T 0) :
    EventuallyPeriodic T := by
  classical
  by_cases hUnb : ∀ N, ∃ n≥N, T n=T 0
  · obtain ⟨f,hf⟩ := hUnb 1
    have ha : ∃ n, 0<n ∧ T n=T 0 := ⟨f,by omega,hf.2⟩
    let a := Nat.find ha
    have aPos : 0<a := (Nat.find_spec ha).1
    have aGood : T a=T 0 := (Nat.find_spec ha).2
    have hDvd (n : ℕ) (hn : T n=T 0) : a∣n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hz : n=0
        · simp [hz]
        · have hLe : a≤n := Nat.find_min' ha ⟨by omega,hn⟩
          have ha' := ih (n-a) (Nat.sub_lt (by omega) aPos) (closed n a hLe hn aGood)
          have he := dvd_add ha' (dvd_refl a)
          simpa [Nat.sub_add_cancel hLe] using he
    have hDown (k r : ℕ) (hr : T (a*(k+r))=T 0) : T (a*k)=T 0 := by
      induction r with
      | zero => simpa using hr
      | succ r ih =>
        apply ih
        have hLe : a≤a*(k+(r+1)) := Nat.le_mul_of_pos_right _ (by omega)
        have hh := closed _ a hLe hr aGood
        have he : a*(k+(r+1))-a=a*(k+r) := by
          rw [←Nat.add_assoc,Nat.mul_add,Nat.mul_one]
          omega
        simpa only [he] using hh
    have hMul (k : ℕ) : T (a*k)=T 0 := by
      obtain ⟨n,hn,h⟩ := hUnb (a*k)
      obtain ⟨q,rfl⟩ := hDvd n h
      have hk : k≤q := Nat.le_of_mul_le_mul_left hn aPos
      exact hDown k (q-k) (by rwa [Nat.add_sub_of_le hk])
    have hEq (n : ℕ) : T n=T 0 ↔ a∣n :=
      ⟨hDvd n,fun ⟨k,hk⟩ => hk ▸ hMul k⟩
    refine ⟨a,aPos,0,fun n _ => ?_⟩
    have he : a∣n+a ↔ a∣n := (Nat.dvd_add_iff_left (dvd_refl a)).symm
    have hh : T (n+a)=T 0 ↔ T n=T 0 := (hEq _).trans (he.trans (hEq _).symm)
    cases h0 : T 0 <;> cases hn1 : T n <;> cases hn2 : T (n+a) <;> simp_all
  · push Not at hUnb
    obtain ⟨N,hN⟩ := hUnb
    refine eventually_constant_periodic T (!(T 0)) N (fun n hn => ?_)
    have he := hN n hn
    cases h0 : T 0 <;> cases hT : T n <;> simp_all

theorem aperiodic_neutral_samples (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T) :
    ∃ b L, 0<b ∧ T b ≠ T 0 ∧ T L=T 0 ∧ T (L+b)=T 0 := by
  by_contra hNo
  apply h
  apply eventually_periodic_of_difference_closed T
  intro u v huv hu hv
  by_contra hDiff
  have hPos : 0<u-v := by
    by_contra hn
    have he : u-v=0 := by omega
    exact hDiff (he ▸ rfl)
  exact hNo ⟨u-v,v,hPos,hDiff,hv,by rwa [Nat.add_comm,Nat.sub_add_cancel huv]⟩

theorem eventually_periodic_of_one_way (T : ℕ → Bool) (d N : ℕ) (hd : 0<d) (b : Bool)
    (mon : ∀ n≥N, T n=b → T (n+d)=b) : EventuallyPeriodic T := by
  classical
  let classHit := fun r : Fin d => ∃ k≥N, k%d=r.val ∧ T k=b
  let first := fun r : Fin d => if h : classHit r then h.choose else N
  let cutoff := N + ∑ r : Fin d, first r
  have hBound (r : Fin d) : first r≤cutoff := by
    have hs : first r ≤ ∑ r : Fin d, first r :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (first i)) (Finset.mem_univ r)
    change first r ≤ N + ∑ r : Fin d, first r
    omega
  have hN : N≤cutoff := by dsimp [cutoff]; omega
  have hStep (m : ℕ) (hm : m≥N) (hB : T m=b) (k : ℕ) : T (m+d*k)=b := by
    induction k with
    | zero => simpa using hB
    | succ k ih =>
      have he : m+d*(k+1)=m+d*k+d := by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
      rw [he]
      exact mon _ (by omega) ih
  have hClass (n : ℕ) (hn : n≥cutoff) (r : Fin d) (hMod : n%d=r.val) :
      T n=b ↔ classHit r := by
    constructor
    · intro he
      exact ⟨n,le_trans hN hn,hMod,he⟩
    · intro h
      have hF : first r = h.choose := dif_pos h
      obtain ⟨hm,hmR,hmB⟩ := h.choose_spec
      have hmN : h.choose≤n := by rw [←hF]; exact le_trans (hBound r) hn
      have he : h.choose ≡ n [MOD d] := hmR.trans hMod.symm
      obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hmN).mp he
      exact hk.symm ▸ hStep _ hm hmB k
  refine ⟨d,hd,cutoff,fun n hn => ?_⟩
  let r : Fin d := ⟨n%d,Nat.mod_lt _ hd⟩
  have hh : (n+d)%d=r.val := by simp [r]
  have he : T (n+d)=b ↔ T n=b :=
    (hClass (n+d) (by omega) r hh).trans (hClass n hn r rfl).symm
  cases hb : b <;> cases ht : T (n+d) <;> cases ht' : T n <;> simp_all

theorem arbitrarily_large_opposite_steps (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T)
    (d N : ℕ) (hd : 0<d) (b : Bool) :
    ∃ m≥N, T m=b ∧ T (m+d)=!b := by
  by_contra hn
  apply h
  apply eventually_periodic_of_one_way T d N hd b
  intro m hm hM
  have he : T (m+d) ≠ !b := fun he => hn ⟨m,hm,hM,he⟩
  cases hb : b <;> cases hT : T (m+d) <;> simp_all

theorem shifted_exact_one_test (T : ℕ → Bool) (h : ¬ EventuallyPeriodic T)
    (r N : ℕ) (hr : r≠1) :
    ∃ c≥N, T (c+1)=false ∧ T (c+r)=true := by
  cases r with
  | zero =>
    obtain ⟨m,hm,hM,hNext⟩ := arbitrarily_large_opposite_steps T h 1 N (by decide) true
    exact ⟨m,hm,hNext,by simpa using hM⟩
  | succ r =>
    have hd : 0<r := by omega
    obtain ⟨m,hm,hM,hNext⟩ := arbitrarily_large_opposite_steps T h r (N+1) hd false
    have he : m-1+1=m := by omega
    have he' : m-1+(r+1)=m+r := by omega
    exact ⟨m-1,by omega,he.symm ▸ hM,he'.symm ▸ hNext⟩

end CofiniteGoods
#print axioms CofiniteGoods.aperiodic_neutral_samples
#print axioms CofiniteGoods.arbitrarily_large_opposite_steps
#print axioms CofiniteGoods.shifted_exact_one_test
