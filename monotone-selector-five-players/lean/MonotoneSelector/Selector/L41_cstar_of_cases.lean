import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L29_vertexOK_inLambda
import MonotoneSelector.Selector.L38_gmin_k23
import MonotoneSelector.Selector.L40_bsIneq_of_case

/-!
# Lemma L41: `cstar_of_cases`

Group: env. Uses: `vertexOK_inLambda` (L29_vertexOK_inLambda), `gmin_k23` (L38_gmin_k23), `bsIneq_of_case` (L40_bsIneq_of_case).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1: "both values of `j` are covered"; the cases give `(c*_{i*})` at every listed vertex.

**Proof hint.** `intro v hex hP1 hP2 t`. `vtx t = lamOf (vertexData.getD t [])` (`rfl`); it is in `Λ` by `vertexOK_inLambda` (the entry is in `vertexData`: `List.getD_eq_getElem`, `List.getElem_mem`, `hlen`; `hV` with `List.all_eq_true`). Case `G_{r_0} ≤ G_{r_1}`: `j = 0`, `gmin_k23` gives `gmin = G_{r_0}`, then `bsIneq_of_case` with `h0 t v hex hP1 hP2 hG`. Otherwise `j = 1` (`le_of_lt`, `(1 : Fin 2).rev = 0` by `decide`) with `h1`. -/
theorem cstar_of_cases (Bm : List ℕ) (istar : Fin 5) (hV : vertexData.all vertexOK = true)
    (hlen : vertexData.length = 1291)
    (h0 : ∀ t : Fin 1291, CaseOK Bm istar 0 (vertexData.getD t []))
    (h1 : ∀ t : Fin 1291, CaseOK Bm istar 1 (vertexData.getD t [])) :
    CStarVertices (topoOf Bm) istar := by
  intro v hex hP1 hP2 t
  have hmem : vertexData.getD t [] ∈ vertexData := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact t.isLt)]
    exact List.getElem_mem _
  have hl : InLambda (vtx t) := vertexOK_inLambda _ (List.all_eq_true.mp hV _ hmem)
  by_cases hG : v (r 0) univ ≤ v (r 1) univ
  · have hg := gmin_k23 v (topoOf Bm) hP1 0 hG
    exact bsIneq_of_case v (topoOf Bm) istar 0 hg (vtx t) hl (h0 t v hex hP1 hP2 hG)
  · have hG' : v (r 1) univ ≤ v (r (1 : Fin 2).rev) univ := by
      have : (1 : Fin 2).rev = 0 := by decide
      rw [this]; exact le_of_lt (not_le.mp hG)
    have hg := gmin_k23 v (topoOf Bm) hP1 1 hG'
    exact bsIneq_of_case v (topoOf Bm) istar 1 hg (vtx t) hl (h1 t v hex hP1 hP2 hG')

end Selector
