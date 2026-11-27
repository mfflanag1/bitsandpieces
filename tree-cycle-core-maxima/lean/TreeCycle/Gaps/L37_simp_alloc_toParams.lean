import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L35_simp_toParams_ell

/-!
# Gaps lemma L37: `simp_alloc_toParams`

Group: simplex. Difficulty guess: medium. Uses: `simp_toParams_ell` (L35_simp_toParams_ell).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L37_simp_alloc_toParams.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex`: the parameters determine `p` through (`eq:diagonal-triangle`) and (`eq:recursion`).

**Proof hint.** `funext ⟨a, t⟩; rcases t with s | k | k; fin_cases a` and `simp [alloc, Params.o, toParams, k.isLt]`. Use `simp_toParams_ell q p s.val (by omega)` for `ell`, `tri_weak_equal hp` for the sector-1 weak players (`α = p(0, L 0)`), and `tri_core_diag hp` for the sector-2 diagonal entries and for `a_(O_s)`; `o_k = ell k + e_k = p(2, O k)`. `linarith`. -/
theorem simp_alloc_toParams {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) :
    alloc q (toParams q p) = p := by
  have hdiag := tri_core_diag hp
  have hw := tri_weak_equal hp
  have hα : (toParams q p).α = p (0, Lab.L 0) := rfl
  funext ⟨a, t⟩
  rcases t with s | k | k
  · have hl : (toParams q p).ell s.val = p (2, Lab.L s) :=
      simp_toParams_ell q p s.val (by have := s.isLt; omega)
    fin_cases a <;> simp [alloc, hl, hα] <;> linarith [hdiag.1 s, hw.1 s]
  · have hd : (toParams q p).d k.val = p (1, Lab.O k) := by simp [toParams]
    have ho : (toParams q p).o k.val = p (2, Lab.O k) := by
      have hl := simp_toParams_ell q p k.val (by have := k.isLt; omega)
      have he : (toParams q p).e k.val = p (2, Lab.O k) - p (2, Lab.L ⟨k.val, by omega⟩) := by
        simp [toParams]
      unfold Params.o
      rw [hl, he]
      ring
    fin_cases a <;> simp [alloc, hd, ho] <;> linarith [hdiag.2.2 k]
  · have hr : (toParams q p).r k.val = p (2, Lab.R k) := by simp [toParams]
    fin_cases a <;> simp [alloc, hr, hα] <;> linarith [hdiag.2.1 k, hw.2 k]

end TriMarket.Gaps
