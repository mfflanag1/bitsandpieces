import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L107_FB_core
import ExactGamesLeximin.ExactGames.Skel.L109_FB_floor
import ExactGamesLeximin.ExactGames.Skel.L08_stagedHyp_of_floor

/-!
# Lemma L110: `FB_lmin`

Group: famB. Uses: `FB_core` (L107_FB_core), `FB_floor` (L109_FB_floor), `stagedHyp_of_floor` (L08_stagedHyp_of_floor).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 7.6**: `Lmin(v) = 1_{{a}∪Q} + (q-1)·1_{f,g}` (levels `1 < q - 1`).

**Proof hint.** `FB.psi q = FB.G q 0` in the core; `staged`, `stagedHyp_of_floor 1`, `FB_floor`. -/
theorem FB_lmin (q : ℕ) (hq : 3 ≤ q) : IsLmin (FB.game q) (FB.psi q) := by
  have hcore : FB.psi q ∈ Core (FB.game q) := by
    have hpsi : FB.psi q = FB.G q 0 := by funext i; rfl
    rw [hpsi]; exact (FB_core q hq).1 0
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  refine staged hcore (stagedHyp_of_floor 1 ?_ (FB_floor q hq))
  intro i
  have := i.isLt
  unfold FB.psi FB.B0
  split_ifs <;> first | (norm_num; done) | (exfalso; omega) | linarith | (exfalso; simp_all; done)

end ExactGames.Skel
