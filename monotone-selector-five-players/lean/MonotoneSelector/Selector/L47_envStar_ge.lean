import MonotoneSelector.Selector.Defs

/-!
# Lemma L47: `envStar_ge`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- definition of `W_{i*}` as a maximum.

**Proof hint.** `unfold BlockFamily.envStar; rw [if_neg h1, if_neg h2]`; `exact Finset.le_sup' (fun k => _) (Finset.mem_univ k)`. -/
theorem envStar_ge {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (istar : Fin n) (k : ι) (S : Finset (Fin n)) (h1 : S ≠ univ) (h2 : S ≠ ∅) :
    F.v k S - (F.G k - F.gmin) * (if istar ∈ S then 1 else 0) ≤ F.envStar istar S := by
  unfold BlockFamily.envStar
  rw [if_neg h1, if_neg h2]
  exact Finset.le_sup' (fun k => F.v k S - (F.G k - F.gmin) * (if istar ∈ S then 1 else 0)) (Finset.mem_univ k)

end Selector
