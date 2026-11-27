import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L26_checkVerts_sound
import MonotoneSelector.Selector.L36_caseOK_of_req

/-!
# Lemma L37: `checkRange_sound`

Group: case. Uses: `checkVerts_sound` (L26_checkVerts_sound), `caseOK_of_req` (L36_caseOK_of_req).
-/

namespace Selector

open Finset PaddingHC

/-- Theorem `thm:B` for one `(T, i*, j)` and a range of vertices: SOUNDNESS of the kernel-checked data.

**Proof hint.** `simp only [checkRange, Bool.and_eq_true] at h` gives `Bm.all (· < 32)`, `topOK ..`, `checkVerts ..`. `V.getD t [] = V[t]` (`List.getD_eq_getElem`) is a member of `(V.drop lo).take (hi - lo)` (`List.getElem_take`, `List.getElem_drop`, `List.getElem_mem` at index `t - lo`). Then `checkVerts_sound` gives the certificates and `caseOK_of_req` concludes (`vertexOK` of the entry from `hV`, `List.all_eq_true`). -/
theorem checkRange_sound (Bm : List ℕ) (istar : Fin 5) (j : Fin 2) (lo hi : ℕ)
    (certs : List (List ℕ)) (h : checkRange vertexData Bm istar.val j.val lo hi certs = true)
    (hV : vertexData.all vertexOK = true) (t : ℕ) (h1 : lo ≤ t) (h2 : t < hi)
    (h3 : t < vertexData.length) : CaseOK Bm istar j (vertexData.getD t []) := by
  generalize vertexData = V at h hV h3 ⊢
  simp only [checkRange, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, hBm⟩, _⟩, _⟩, htop⟩, hcv⟩ := h
  have hB : ∀ m ∈ Bm, m < 32 := by
    intro m hm
    have := List.all_eq_true.1 hBm m hm
    simpa [Nat.blt_eq] using this
  have hidx : t - lo < ((V.drop lo).take (hi - lo)).length := by
    simp; omega
  have hmem0 := List.getElem_mem hidx
  have he : ((V.drop lo).take (hi - lo))[t - lo] = V[t] := by
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [he] at hmem0
  have hget : V.getD t [] = V[t] := List.getD_eq_getElem _ _ h3
  rw [hget]
  have hl : vertexOK V[t] = true :=
    List.all_eq_true.1 hV _ (List.getElem_mem h3)
  have hreq := checkVerts_sound Bm istar.val j.val _ _ certs hcv _ hmem0
  exact caseOK_of_req Bm hB istar j _ hl htop hreq

end Selector
