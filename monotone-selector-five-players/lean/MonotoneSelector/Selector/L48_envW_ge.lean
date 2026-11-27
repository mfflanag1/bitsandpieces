import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L42_gmin_le

/-!
# Lemma L48: `envW_ge`

Group: C. Uses: `gmin_le` (L42_gmin_le).
-/

namespace Selector

open Finset PaddingHC

/-- Theorem `thm:C`: `x^k(S) ≥ y(S) ≥ W(S) ≥ v^k(S)` "because `G_k - g ≥ 0`".

**Proof hint.** `v^k(S) ≤ max_k v^k(S) = W(S)` (`unfold BlockFamily.envW; rw [if_neg h1, if_neg h2]`, `Finset.le_sup'`), and the subtracted term is `≥ 0` by `gmin_le` (split the `if`). -/
theorem envW_ge {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (istar : Fin n) (k : ι) (S : Finset (Fin n)) (h1 : S ≠ univ) (h2 : S ≠ ∅) :
    F.v k S - (F.G k - F.gmin) * (if istar ∈ S then 1 else 0) ≤ F.envW S := by
  unfold BlockFamily.envW
  rw [if_neg h1, if_neg h2]
  have h3 : 0 ≤ (F.G k - F.gmin) * (if istar ∈ S then 1 else 0) :=
    mul_nonneg (sub_nonneg.2 (gmin_le F k)) (by split_ifs <;> norm_num)
  have h4 := Finset.le_sup' (fun k => F.v k S) (Finset.mem_univ k)
  linarith

end Selector
