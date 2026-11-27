import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L07_ofMask_31
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L11_evalF_xsum
import MonotoneSelector.Selector.L12_famVal_xkey
import MonotoneSelector.Selector.L13_famVal_vkey

/-!
# Lemma L14: `wit_rows`

Group: rows. Uses: `ofMask_31` (L07_ofMask_31), `fin5_facts` (L10_fin5_facts), `evalF_xsum` (L11_evalF_xsum), `famVal_xkey` (L12_famVal_xkey), `famVal_vkey` (L13_famVal_vkey).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "The cone": `x^{a,S}(N) = v^a(N)`, `x^{a,S}(S) = v^a(S)`, `x^{a,S}(U) ≥ v^a(U)`.

**Proof hint.** `evalF (e :: f) = e.2 * val e.1 + evalF f` (`simp [evalF]`), `evalF_xsum`, `famVal_vkey`, and `famVal_xkey` inside the sum (`Finset.sum_congr`, with `p.val < 5` and `fin5 p.val = p` from `fin5_facts`). Then: E1 is `x(N) = v^a(N)` (`(hx _ _).1.1`, `ofMask_31`); E2 is tightness `(hx _ _).2`; W is `(hx _ _).1.2 (ofMask U)`. Paper: `x^{a,S} ∈ C(v^a)` tight at `S` exists because `v^a` is exact. -/
theorem wit_rows (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ)
    (hx : ∀ a S, x a S ∈ Core (v a) ∧ ∑ p ∈ ofMask S, x a S p = v a (ofMask S))
    (a S U : ℕ) (ha : a < 5) (hS : S < 32) (hU : U < 32) :
    evalF (famVal v x) ((vkey a 31, -1) :: xsum a S 31 1) = 0 ∧
    evalF (famVal v x) ((vkey a S, -1) :: xsum a S S 1) = 0 ∧
    evalF (famVal v x) ((vkey a U, 1) :: xsum a S U (-1)) ≤ 0 := by
  have key : ∀ c : ℤ, ∀ W : ℕ, W < 32 →
      evalF (famVal v x) (xsum a S W c) = c * ∑ p ∈ ofMask W, x (fin5 a) S p := by
    intro c W _
    rw [evalF_xsum]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [famVal_xkey v x a S p.val ha hS p.isLt, (fin5_facts).1 p]
  have hc : ∀ (e : ℕ × ℤ) (f : Form), evalF (famVal v x) (e :: f) =
      (e.2 : ℝ) * famVal v x e.1 + evalF (famVal v x) f := by
    intro e f; simp [evalF]
  have hN := key 1 31 (by norm_num)
  have hS' := key 1 S hS
  have hU' := key (-1) U hU
  have hxS := hx (fin5 a) S
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hN, famVal_vkey v x a 31 ha (by norm_num), ofMask_31]
    have := hxS.1.1
    simp only [Int.cast_neg, Int.cast_one]
    linarith
  · rw [hc, hS', famVal_vkey v x a S ha hS]
    have := hxS.2
    simp only [Int.cast_neg, Int.cast_one]
    linarith
  · rw [hc, hU', famVal_vkey v x a U ha hU]
    have := hxS.1.2 (ofMask U)
    simp only [Int.cast_neg, Int.cast_one]
    linarith

end Selector
