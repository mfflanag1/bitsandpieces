import Mathlib
import GoldbachFormal.Dyadic.CertDefs

/-!
# Dyadic reflection-even signs: definitions

Encoding (see `STATEMENTS.md`). A sign function is any `h : ℕ → ℤ`; only its values at odd
naturals matter (odd naturals are exactly the positive odd integers).

* `OddSign h`: `h` is completely multiplicative on the odd naturals and `h n ∈ {1, -1}` for every
  odd `n`.
* `ReflEven k h`: `h v = h (2 ^ k - v)` for every odd `v < 2 ^ k`.
* `Admissible k h`: both of the above ("admissible at `2 ^ k`").
-/

namespace DyadicSign

/-- `h` is completely multiplicative on the odd naturals and `±1`-valued there. -/
structure OddSign (h : ℕ → ℤ) : Prop where
  mul : ∀ a b, Odd a → Odd b → h (a * b) = h a * h b
  sign : ∀ n, Odd n → h n = 1 ∨ h n = -1

/-- Reflection-evenness at the centre `2 ^ k`. -/
def ReflEven (k : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ v, Odd v → v < 2 ^ k → h v = h (2 ^ k - v)

/-- `h` is admissible at `2 ^ k`. -/
structure Admissible (k : ℕ) (h : ℕ → ℤ) : Prop extends OddSign h where
  refl : ReflEven k h

namespace OddSign

variable {h : ℕ → ℤ}

theorem sq_eq_one (H : OddSign h) {n : ℕ} (hn : Odd n) : h n * h n = 1 := by
  rcases H.sign n hn with e | e <;> rw [e] <;> norm_num

theorem one (H : OddSign h) : h 1 = 1 := by
  have h1 := H.mul 1 1 odd_one odd_one
  rcases H.sign 1 odd_one with e | e
  · exact e
  · rw [mul_one, e] at h1; norm_num at h1

/-- `h (n * m^2) = h n` for odd `n, m`. -/
theorem mul_sq (H : OddSign h) {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    h (n * (m * m)) = h n := by
  rw [H.mul _ _ hn (hm.mul hm), H.mul _ _ hm hm, H.sq_eq_one hm]; simp

/-- If `h a * h b = 1` then `h a = h b`. -/
theorem eq_of_mul_eq_one (H : OddSign h) {a b : ℕ} (hb : Odd b) (e : h a * h b = 1) :
    h a = h b := by
  rcases H.sign b hb with f | f <;> rw [f] at e ⊢ <;> linarith

theorem pow_bexp_sign (H : OddSign h) (p : ℕ) : h 3 ^ bexp p = 1 ∨ h 3 ^ bexp p = -1 := by
  unfold bexp
  split_ifs
  · rw [pow_one]; exact H.sign 3 (by decide)
  · left; rw [pow_zero]

end OddSign

end DyadicSign
