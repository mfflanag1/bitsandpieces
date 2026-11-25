import GoldbachFormal.Dyadic.Defs

/-!
# The model characters (SEED_THEOREM Corollary 7, easy direction)

* `1` is admissible at every `2 ^ k`; `χ₈` (values `1, -1, -1, 1` on `1, 3, 5, 7 mod 8`) is
  admissible at every `2 ^ k` with `k ≥ 3`.
* `χ₋₄ = ZMod.χ₄` (for `k ≥ 2`) and `χ₋₈ = ZMod.χ₈'` (for `k ≥ 3`) are reflection-odd:
  `g v * g (2 ^ k - v) = -1` for every odd `v < 2 ^ k`.
* Normalisation: for a `±1` completely multiplicative `g` and `k ≥ 2`, `g` is reflection-odd at
  `2 ^ k` iff `g · χ₄` is reflection-even there.
-/

namespace DyadicSign

open ZMod

/-- The sign function `n ↦ χ₈ n` on naturals. -/
def chi8 (n : ℕ) : ℤ := χ₈ (n : ZMod 8)

theorem chi8_eq (n : ℕ) : chi8 n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 :=
  χ₈_nat_eq_if_mod_eight n

theorem admissible_one (k : ℕ) : Admissible k (fun _ => 1) where
  mul _ _ _ _ := by norm_num
  sign _ _ := Or.inl rfl
  refl _ _ _ := rfl

theorem oddSign_chi8 : OddSign chi8 where
  mul a b _ _ := by simp [chi8, Nat.cast_mul, map_mul]
  sign n hn := by
    rw [chi8_eq]; have := Nat.odd_iff.mp hn
    split_ifs <;> simp_all

/-- For `k ≥ 3`, `2 ^ k = 8 t`. -/
theorem two_pow_eq_eight_mul {k : ℕ} (hk : 3 ≤ k) : ∃ t, 2 ^ k = 8 * t :=
  ⟨2 ^ (k - 3), by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega⟩

theorem two_pow_eq_four_mul {k : ℕ} (hk : 2 ≤ k) : ∃ t, 2 ^ k = 4 * t :=
  ⟨2 ^ (k - 2), by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩

theorem admissible_chi8 {k : ℕ} (hk : 3 ≤ k) : Admissible k chi8 :=
  { oddSign_chi8 with
    refl := by
      intro v hv hvk
      obtain ⟨t, ht⟩ := two_pow_eq_eight_mul hk
      have := Nat.odd_iff.mp hv
      rw [chi8_eq, chi8_eq, ht]
      rw [ht] at hvk
      split_ifs <;> omega }

/-- `χ₋₄` is reflection-odd at `2 ^ k` for `k ≥ 2`. -/
theorem chi4_reflOdd {k : ℕ} (hk : 2 ≤ k) {v : ℕ} (hv : Odd v) (hvk : v < 2 ^ k) :
    χ₄ (v : ZMod 4) * χ₄ ((2 ^ k - v : ℕ) : ZMod 4) = -1 := by
  obtain ⟨t, ht⟩ := two_pow_eq_four_mul hk
  have := Nat.odd_iff.mp hv
  rw [χ₄_nat_eq_if_mod_four, χ₄_nat_eq_if_mod_four, ht]
  rw [ht] at hvk
  split_ifs <;> omega

/-- `χ₋₈` is reflection-odd at `2 ^ k` for `k ≥ 3`. -/
theorem chi8'_reflOdd {k : ℕ} (hk : 3 ≤ k) {v : ℕ} (hv : Odd v) (hvk : v < 2 ^ k) :
    χ₈' (v : ZMod 8) * χ₈' ((2 ^ k - v : ℕ) : ZMod 8) = -1 := by
  obtain ⟨t, ht⟩ := two_pow_eq_eight_mul hk
  have := Nat.odd_iff.mp hv
  rw [χ₈'_nat_eq_if_mod_eight, χ₈'_nat_eq_if_mod_eight, ht]
  rw [ht] at hvk
  split_ifs <;> omega

/-- Normalisation `h = g χ₋₄`: for `k ≥ 2` and a `±1` completely multiplicative `g`, `g` is
reflection-odd at `2 ^ k` iff `n ↦ g n * χ₄ n` is reflection-even at `2 ^ k`. -/
theorem reflOdd_iff_reflEven_mul_chi4 {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℤ} (G : OddSign g) :
    (∀ v, Odd v → v < 2 ^ k → g v * g (2 ^ k - v) = -1) ↔
      ReflEven k (fun n => g n * χ₄ (n : ZMod 4)) := by
  have hodd : ∀ v, Odd v → v < 2 ^ k → Odd (2 ^ k - v) := fun v hv hvk =>
    Nat.Even.sub_odd hvk.le ((Nat.even_pow' (by omega)).mpr even_two) hv
  have hchi : ∀ v, Odd v → v < 2 ^ k →
      χ₄ ((2 ^ k - v : ℕ) : ZMod 4) = -χ₄ (v : ZMod 4) := by
    intro v hv hvk
    have e := chi4_reflOdd hk hv hvk
    have hs : χ₄ (v : ZMod 4) = 1 ∨ χ₄ (v : ZMod 4) = -1 := by
      rw [χ₄_nat_eq_if_mod_four]; have := Nat.odd_iff.mp hv; split_ifs <;> simp_all
    rcases hs with s | s <;> rw [s] at e ⊢ <;> linarith
  have hc2 : ∀ v : ℕ, Odd v → χ₄ (v : ZMod 4) * χ₄ (v : ZMod 4) = 1 := by
    intro v hv
    rw [χ₄_nat_eq_if_mod_four]; have := Nat.odd_iff.mp hv; split_ifs <;> simp_all
  constructor
  · intro hg v hv hvk
    have e := hg v hv hvk
    have ht2 := G.sq_eq_one (hodd v hv hvk)
    show g v * χ₄ (v : ZMod 4) = g (2 ^ k - v) * χ₄ ((2 ^ k - v : ℕ) : ZMod 4)
    rw [hchi v hv hvk]
    linear_combination (χ₄ (v : ZMod 4) * g (2 ^ k - v)) * e - (χ₄ (v : ZMod 4) * g v) * ht2
  · intro hr v hv hvk
    have e : g v * χ₄ (v : ZMod 4) = g (2 ^ k - v) * χ₄ ((2 ^ k - v : ℕ) : ZMod 4) :=
      hr v hv hvk
    rw [hchi v hv hvk] at e
    have ht2 := G.sq_eq_one (hodd v hv hvk)
    have hc := hc2 v hv
    linear_combination (g (2 ^ k - v) * χ₄ (v : ZMod 4)) * e
      - (g (2 ^ k - v) * (g v + g (2 ^ k - v))) * hc - ht2

end DyadicSign
