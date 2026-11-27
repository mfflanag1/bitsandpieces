import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L23_tri_core_diagR
import TreeCycle.Gaps.L24_tri_weak_equalR

/-!
# Gaps lemma L25: `tri_stepR`

Group: realtri. Difficulty guess: medium. Uses: `mem_coreR_iff` (L21_mem_coreR_iff), `tri_core_diagR` (L23_tri_core_diagR), `tri_weak_equalR` (L24_tri_weak_equalR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L25_tri_stepR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Coverage of `E_s` and `N_s` reads `o_s ≥ l_(s-1)` and `l_s ≥ α + r_s + d_s + o_s` (paper l. 532–539), over `ℝ`.

**Proof hint.** Copy the proof of `tri_step` (L15) with `mem_coreR_iff`, `tri_core_diagR`, `tri_weak_equalR`. -/
theorem tri_stepR {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) (k : Fin q) :
    p (2, Lab.L k.castSucc) ≤ p (2, Lab.O k) ∧
      p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k) + p (2, Lab.O k) ≤ p (2, Lab.L k.succ) := by
  have hdiag := tri_core_diagR hp
  have hw := tri_weak_equalR hp
  have hcov : ∀ t : Team (Lab q), ((Mq q).worth t : ℝ) ≤ payR p t :=
    fun t => ((mem_coreR_iff _ p).mp hp).2.1 t
  constructor
  · have hE := hcov (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)
    have hE' : (Mq q).worth (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k) = 1 := by
      simp [Market.worth, Mq, triA, triB, triC]
    rw [hE', Rat.cast_one] at hE
    have h2 : payR p (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)
        = p (0, Lab.L k.castSucc) + p (1, Lab.L k.castSucc) + p (2, Lab.O k) := rfl
    have h3 := hdiag.1 k.castSucc
    linarith
  · have hN := hcov (Lab.O k, Lab.R k, Lab.L k.succ)
    have hN' : (Mq q).worth (Lab.O k, Lab.R k, Lab.L k.succ) = 5 := by
      simp [Market.worth, Mq, triA, triB, triC]
      norm_num
    rw [hN'] at hN
    push_cast at hN
    have h2 : payR p (Lab.O k, Lab.R k, Lab.L k.succ)
        = p (0, Lab.O k) + p (1, Lab.R k) + p (2, Lab.L k.succ) := rfl
    have h3 := hdiag.2.2 k
    have h4 := hdiag.2.1 k
    have h5 := hw.2 k
    linarith

end TriMarket.Gaps
