import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L18: `wt_hasDeriv`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Derivative of a deletion weight `q^a (1-q)^c`.

**Proof hint.** `HasDerivAt.mul` of `hasDerivAt_pow` and `(hasDerivAt_pow ..).comp` with `hasDerivAt_id`/`const_sub`; then `ring_nf`/`convert ... using 1; ring`. Natural-number exponents `a - 1` and `c - 1` match Mathlib's `hasDerivAt_pow` (`n * x^(n-1)`), including `n = 0`. -/
theorem wt_hasDeriv {ι : Type*} [DecidableEq ι] (s S : Finset ι) (q : ℝ) :
    HasDerivAt (fun q => wt s S q)
      (((s.card - S.card : ℕ) : ℝ) * q ^ (s.card - S.card - 1) * (1 - q) ^ S.card -
        (S.card : ℝ) * q ^ (s.card - S.card) * (1 - q) ^ (S.card - 1)) q := by
  have h2 := ((hasDerivAt_id' q).const_sub 1).pow (S.card)
  have h3 := (hasDerivAt_pow (s.card - S.card) q).mul h2
  unfold wt
  convert h3 using 1 <;> first | rfl | (simp only [Pi.pow_apply, Pi.mul_apply]; ring)

end Withholding.Skel
