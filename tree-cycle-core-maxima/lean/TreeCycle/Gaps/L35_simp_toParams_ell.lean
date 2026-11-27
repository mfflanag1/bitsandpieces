import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L35: `simp_toParams_ell` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The recursion (`eq:recursion`) inverts `toParams`: `l_s` computed from the parameters of `p` is `p(c_(L_s))`.

**Proof hint.** Induction on `s`. `ell 0 = l0 = p(2, L 0)` (`simp [Params.ell, toParams]`). Step `s+1 ≤ q`: `Params.ell`, `Finset.sum_range_succ`; the new summand `α + d_s + r_s + e_s + f_s` with `s < q` (`dif_pos`) telescopes to `p(2, L (s+1)) - p(2, L s)` (`ring`). Note `Fin.mk` proofs are irrelevant (`Fin.ext`/`rfl`). -/
theorem simp_toParams_ell (q : ℕ) (p : Player (Lab q) → ℚ) (s : ℕ) (hs : s ≤ q) :
    (toParams q p).ell s = p (2, Lab.L ⟨s, by omega⟩) := by
  induction s with
  | zero => simp [Params.ell, toParams]
  | succ n ih =>
    have hn : n < q := by omega
    have hstep : (toParams q p).ell (n + 1) =
        (toParams q p).ell n + ((toParams q p).α + (toParams q p).d n + (toParams q p).r n +
          (toParams q p).e n + (toParams q p).f n) := by
      unfold Params.ell
      rw [Finset.sum_range_succ]
      ring
    rw [hstep, ih (by omega)]
    simp only [toParams, hn, ↓reduceDIte]
    ring

end TriMarket.Gaps
