import WithholdingNetworks.Skel.DefsForms

/-!
# Definitions: the class `𝔉_d` (Proposition 4.5 and Proposition F.1(a) beyond
min-linear technologies)

Manuscript l. 379–388: the technology `F : ℝ_+^d → ℝ_+` is finite-valued, coordinatewise
nondecreasing, concave and positively homogeneous of degree one. No continuity at the boundary
of the orthant is assumed. Only values on the orthant `Set.Ici 0` matter.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F ∈ 𝔉_d`: nonnegative on the orthant, nondecreasing, concave and positively homogeneous of
degree one there (`F(c x) = c F(x)` for `c > 0`). -/
structure IsFd (G : (Fin d → ℝ) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ G x
  mono : ∀ x y, 0 ≤ x → x ≤ y → G x ≤ G y
  concave : ConcaveOn ℝ (Set.Ici 0) G
  homog : ∀ (c : ℝ), 0 < c → ∀ x, 0 ≤ x → G (c • x) = c * G x

/-- The grand-marginal rule of Proposition 4.5 for a general technology:
`U_i(b) = F(C) - F(C - b_i)`. -/
def UG (G : (Fin d → ℝ) → ℝ) (b : ι → Fin d → ℝ) (i : ι) : ℝ := G (agg b) - G (agg b - b i)

end Withholding.Skel
