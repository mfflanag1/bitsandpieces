import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L13_tri_core_diag
import TreeCycle.Pilot.L14_tri_weak_equal

/-!
# Pilot lemma L15: `tri_step`

Group: triangle. Difficulty guess: medium. Uses: `tri_core_diag` (L13_tri_core_diag), `tri_weak_equal` (L14_tri_weak_equal).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L15_tri_step.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Coverage of `E_s = (a_(L_(s-1)), b_(L_(s-1)), c_(O_s))` and `N_s = (a_(O_s), b_(R_s), c_(L_s))` reads `o_s ≥ l_(s-1)` and `l_s ≥ α + r_s + d_s + o_s`.

**Proof hint.** `E_k = (L k.castSucc, L k.castSucc, O k)` has worth `C(L_k, O_k) = 1`; with the tight diagonal
team at `L k.castSucc` (`tri_core_diag`) this gives the first inequality.
`N_k = (O k, R k, L k.succ)` has worth `A(O,R) + B(O,L_(k+1)) + C(R_k, L_(k+1)) = 2 + 2 + 1 = 5`
(`simp [Market.worth, Mq, triA, triB, triC]`). Its coverage, the diagonal identities
`p(0,O k) = 4 - p(1,O k) - p(2,O k)`, `p(1,R k) = 1 - p(0,R k) - p(2,R k)` and
`p(0,R k) = p(0,L 0)` (`tri_weak_equal`) give the second; `linarith`. -/
theorem tri_step {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) (k : Fin q) :
    p (2, Lab.L k.castSucc) ≤ p (2, Lab.O k) ∧
      p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k) + p (2, Lab.O k) ≤ p (2, Lab.L k.succ) := by
  have hdiag := tri_core_diag hp
  have hw := tri_weak_equal hp
  have hcov : ∀ t : Team (Lab q), (Mq q).worth t ≤ pay p t :=
    fun t => ((mem_core_iff (Mq q) p).mp hp).1.2 t
  constructor
  · have hE := hcov (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)
    have hE' : (Mq q).worth (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k) = 1 := by
      simp [Market.worth, Mq, triA, triB, triC]
    rw [hE'] at hE
    have h2 : pay p (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)
        = p (0, Lab.L k.castSucc) + p (1, Lab.L k.castSucc) + p (2, Lab.O k) := rfl
    have h3 := hdiag.1 k.castSucc
    linarith
  · have hN := hcov (Lab.O k, Lab.R k, Lab.L k.succ)
    have hN' : (Mq q).worth (Lab.O k, Lab.R k, Lab.L k.succ) = 5 := by
      simp [Market.worth, Mq, triA, triB, triC]
      norm_num
    rw [hN'] at hN
    have h2 : pay p (Lab.O k, Lab.R k, Lab.L k.succ)
        = p (0, Lab.O k) + p (1, Lab.R k) + p (2, Lab.L k.succ) := rfl
    have h3 := hdiag.2.2 k
    have h4 := hdiag.2.1 k
    have h5 := hw.2 k
    linarith

end TriMarket.Pilot
