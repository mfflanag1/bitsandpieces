import GoldbachFormal.Dyadic.Defs

/-!
# Transport of reflection rows (SEED_THEOREM Lemma 5; phase4_rank Theorem 2)

If `k0 ≥ 3`, `k ≥ 3` and `(k0 - 2) ∣ (k - 2)`, then every `h` admissible at `2 ^ k` is
reflection-even at `2 ^ k0`.

Proof (pure algebra). Let `r` be odd, `r < 2 ^ k0`, `s = 2 ^ k0 - r`, `a = 2 ^ (k0 - 2)`,
`u = 2a - r`, `Q = a ^ 2`, `P = r s`, and `n = (k - 2) / (k0 - 2) ≥ 1`. The Lucas-type
sequences `C, L` with `F (n+2) = u F (n+1) - Q F n`, `(C 0, C 1) = (2, u)`, `(L 0, L 1) = (0, 1)`
satisfy `C n ^ 2 + P L n ^ 2 = 4 Q ^ n` and are odd for `n ≥ 1`. The two odd positive numbers
`2 a ^ n ± C n` sum to `4 a ^ n = 2 ^ k` and have product `P (L n) ^ 2`, so
`1 = h (e₊) h (e₋) = h (r s L ^ 2) = h r h s`.
-/

namespace DyadicSign

/-- Lucas-type sequence `C`: `C 0 = 2`, `C 1 = u`, `C (n+2) = u C (n+1) - Q C n`. -/
def lucC (u Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => u
  | (n + 2) => u * lucC u Q (n + 1) - Q * lucC u Q n

/-- Lucas-type sequence `L`: `L 0 = 0`, `L 1 = 1`, `L (n+2) = u L (n+1) - Q L n`. -/
def lucL (u Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => u * lucL u Q (n + 1) - Q * lucL u Q n

theorem luc_identity (u Q P : ℤ) (hP : u ^ 2 + P = 4 * Q) (n : ℕ) :
    lucC u Q n ^ 2 + P * lucL u Q n ^ 2 = 4 * Q ^ n ∧
    lucC u Q (n + 1) ^ 2 + P * lucL u Q (n + 1) ^ 2 = 4 * Q ^ (n + 1) ∧
    lucC u Q (n + 1) * lucC u Q n + P * (lucL u Q (n + 1) * lucL u Q n) = 2 * u * Q ^ n := by
  induction n with
  | zero =>
    simp only [lucC, lucL, pow_zero]
    refine ⟨by ring, by linear_combination hP, by ring⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, ?_, ?_⟩
    · simp only [lucC, lucL]
      linear_combination u ^ 2 * h1 - 2 * u * Q * h2 + Q ^ 2 * h0
    · simp only [lucC, lucL]
      linear_combination u * h1 - Q * h2

theorem luc_odd (u Q : ℤ) (hu : Odd u) (hQ : Even Q) (n : ℕ) :
    (Odd (lucC u Q (n + 1)) ∧ Odd (lucC u Q (n + 2))) ∧
    (Odd (lucL u Q (n + 1)) ∧ Odd (lucL u Q (n + 2))) := by
  induction n with
  | zero =>
    simp only [lucC, lucL]
    refine ⟨⟨hu, ?_⟩, ⟨odd_one, ?_⟩⟩
    · exact (hu.mul hu).sub_even (hQ.mul_right 2)
    · exact (hu.mul odd_one).sub_even (hQ.mul_right 0)
  | succ n ih =>
    obtain ⟨⟨c1, c2⟩, ⟨l1, l2⟩⟩ := ih
    refine ⟨⟨c2, ?_⟩, ⟨l2, ?_⟩⟩
    · show Odd (u * lucC u Q (n + 2) - Q * lucC u Q (n + 1))
      exact (hu.mul c2).sub_even (hQ.mul_right _)
    · show Odd (u * lucL u Q (n + 2) - Q * lucL u Q (n + 1))
      exact (hu.mul l2).sub_even (hQ.mul_right _)

/-- The algebraic core of Lemma 5: a row at `2 ^ k0` yields a pair of odd positive integers
summing to `2 ^ (2 + n (k0 - 2))` whose product is `r (2 ^ k0 - r)` times an odd square. -/
theorem transport_row {k0 n r : ℕ} (hk0 : 3 ≤ k0) (hn : 1 ≤ n) (hr : Odd r) (hrk : r < 2 ^ k0) :
    ∃ x y L : ℕ, Odd x ∧ Odd y ∧ Odd L ∧ x + y = 2 ^ (2 + n * (k0 - 2)) ∧
      x * y = r * (2 ^ k0 - r) * (L * L) := by
  set a : ℕ := 2 ^ (k0 - 2) with ha
  have h2k0 : 2 ^ k0 = 4 * a := by
    rw [ha, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have haeven : Even a := by
    rw [ha]; exact (Nat.even_pow' (by omega)).mpr even_two
  set s : ℕ := 2 ^ k0 - r with hs
  have hrs : r + s = 4 * a := by omega
  set u : ℤ := 2 * (a : ℤ) - r with hu
  set Q : ℤ := (a : ℤ) ^ 2 with hQ
  set P : ℤ := (r : ℤ) * s with hP
  have hPpos : 0 < P := by
    have : 0 < s := by omega
    have : 0 < r := hr.pos
    positivity
  have hPQ : u ^ 2 + P = 4 * Q := by
    have : (s : ℤ) = 4 * a - r := by omega
    rw [hu, hQ, hP, this]; ring
  have huodd : Odd u := by
    rw [hu]; exact (even_two.mul_right _).sub_odd (by exact_mod_cast hr)
  have hQeven : Even Q := by
    have hae : Even (a : ℤ) := by exact_mod_cast haeven
    rw [hQ]; exact hae.pow_of_ne_zero (by norm_num)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set C := lucC u Q (m + 1) with hC
  set L := lucL u Q (m + 1) with hL
  have hid : C ^ 2 + P * L ^ 2 = 4 * Q ^ (m + 1) := (luc_identity u Q P hPQ (m + 1)).1
  have hCodd : Odd C := (luc_odd u Q huodd hQeven m).1.1
  have hLodd : Odd L := (luc_odd u Q huodd hQeven m).2.1
  set T : ℤ := 2 * (a : ℤ) ^ (m + 1) with hT
  have hTC : T ^ 2 - C ^ 2 = P * L ^ 2 := by
    rw [hT]
    have : (4 : ℤ) * Q ^ (m + 1) = 4 * ((a : ℤ) ^ (m + 1)) ^ 2 := by rw [hQ]; ring
    linear_combination -hid - this
  have hLne : L ≠ 0 := by rintro h0; rw [h0] at hLodd; exact (by decide : ¬ Odd (0 : ℤ)) hLodd
  have hpos : 0 < P * L ^ 2 := mul_pos hPpos (by positivity)
  have hTpos : 0 < T := by rw [hT]; have : (0 : ℤ) < a := by rw [ha]; positivity
                           positivity
  have hlt : |C| < T := by
    apply abs_lt_of_sq_lt_sq _ hTpos.le
    nlinarith
  have he1 : 0 < T + C := by have := neg_abs_le C; linarith
  have he2 : 0 < T - C := by have := le_abs_self C; linarith
  refine ⟨(T + C).toNat, (T - C).toNat, L.natAbs, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((T + C).toNat : ℤ) = T + C := Int.toNat_of_nonneg he1.le
    have hev : Even T := by rw [hT]; exact even_two.mul_right _
    have : Odd (((T + C).toNat : ℕ) : ℤ) := by rw [this]; exact hev.add_odd hCodd
    exact_mod_cast this
  · have : ((T - C).toNat : ℤ) = T - C := Int.toNat_of_nonneg he2.le
    have hev : Even T := by rw [hT]; exact even_two.mul_right _
    have : Odd (((T - C).toNat : ℕ) : ℤ) := by rw [this]; exact hev.sub_odd hCodd
    exact_mod_cast this
  · exact Int.natAbs_odd.mpr hLodd
  · have e : (((T + C).toNat + (T - C).toNat : ℕ) : ℤ) = ((2 ^ (2 + (m + 1) * (k0 - 2)) : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg he1.le, Int.toNat_of_nonneg he2.le, hT]
      have h1 : (2 : ℤ) ^ (2 + (m + 1) * (k0 - 2)) = 4 * ((2 : ℤ) ^ (k0 - 2)) ^ (m + 1) := by
        rw [pow_add, mul_comm (m + 1), pow_mul]; norm_num
      have h2 : (a : ℤ) = 2 ^ (k0 - 2) := by rw [ha]; push_cast; rfl
      rw [h1, h2]; ring
    exact_mod_cast e
  · have e : (((T + C).toNat * (T - C).toNat : ℕ) : ℤ) =
        ((r * (2 ^ k0 - r) * (L.natAbs * L.natAbs) : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg he1.le, Int.toNat_of_nonneg he2.le]
      have hs' : ((2 ^ k0 - r : ℕ) : ℤ) = s := by rw [hs]
      rw [hs', abs_mul_abs_self L]
      have : (T + C) * (T - C) = T ^ 2 - C ^ 2 := by ring
      rw [this, hTC, hP]; ring
    exact_mod_cast e

/-- **Transport** (SEED_THEOREM Lemma 5 / phase4_rank Theorem 2): if `(k0 - 2) ∣ (k - 2)` then
admissibility at `2 ^ k` implies reflection-evenness at `2 ^ k0`. -/
theorem reflEven_of_dvd {k k0 : ℕ} {h : ℕ → ℤ} (hk0 : 3 ≤ k0) (hk : 3 ≤ k)
    (hdvd : (k0 - 2) ∣ (k - 2)) (H : Admissible k h) : ReflEven k0 h := by
  intro r hr hrk
  obtain ⟨n, hn⟩ := hdvd
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero] at hn; omega
    · exact h0
  obtain ⟨x, y, L, hx, hy, hL, hsum, hprod⟩ := transport_row hk0 hn1 hr hrk
  have hk' : 2 + n * (k0 - 2) = k := by
    rw [mul_comm]; generalize (k0 - 2) * n = t at hn ⊢; omega
  rw [hk'] at hsum
  have hxk : x < 2 ^ k := by have := hy.pos; omega
  have hrefl := H.refl x hx hxk
  have hy' : 2 ^ k - x = y := by omega
  rw [hy'] at hrefl
  have hs : Odd (2 ^ k0 - r) := by
    have : Odd (r * (2 ^ k0 - r) * (L * L)) := by rw [← hprod]; exact hx.mul hy
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp this).1).2
  have h1 : h (x * y) = 1 := by
    rw [H.mul _ _ hx hy, hrefl]; exact H.sq_eq_one hy
  rw [hprod, H.mul_sq (hr.mul hs) hL, H.mul _ _ hr hs] at h1
  exact H.toOddSign.eq_of_mul_eq_one hs h1

theorem admissible_of_dvd {k k0 : ℕ} {h : ℕ → ℤ} (hk0 : 3 ≤ k0) (hk : 3 ≤ k)
    (hdvd : (k0 - 2) ∣ (k - 2)) (H : Admissible k h) : Admissible k0 h :=
  { H.toOddSign with refl := reflEven_of_dvd hk0 hk hdvd H }

/-- **Uniform small-prime lemma** (SEED_THEOREM, proof of Theorem 1; phase4_rank Corollary 1a):
for every `k ≥ 3` and every `h` admissible at `2 ^ k`, `h 7 = 1` and `h 5 = h 3`. -/
theorem uniform_core {k : ℕ} {h : ℕ → ℤ} (hk : 3 ≤ k) (H : Admissible k h) :
    h 7 = 1 ∧ h 5 = h 3 := by
  have H3 : ReflEven 3 h := reflEven_of_dvd le_rfl hk (by simp) H
  have e1 := H3 1 odd_one (by norm_num)
  have e3 := H3 3 (by decide) (by norm_num)
  norm_num at e1 e3
  exact ⟨by rw [← e1, H.toOddSign.one], e3.symm⟩

end DyadicSign
