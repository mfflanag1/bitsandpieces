import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L100_FA_core
import ExactGamesLeximin.ExactGames.Skel.L102_FA_floor
import ExactGamesLeximin.ExactGames.Skel.L08_stagedHyp_of_floor

/-!
# Lemma L103: `FA_lmin`

Group: famA. Uses: `FA_core` (L100_FA_core), `FA_floor` (L102_FA_floor), `stagedHyp_of_floor` (L08_stagedHyp_of_floor).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 7.5**: `Lmin(v) = 1_{P∪Q} + 2·1_{f,g}`.

**Proof hint.** `FA.psi p q = FA.G p q (.inl 0)` in the core; `staged`, `stagedHyp_of_floor 1`, `FA_floor`. -/
theorem FA_lmin (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) : IsLmin (FA.game p q) (FA.psi p q) := by
  have hcore : FA.psi p q ∈ Core (FA.game p q) := by
    have hpsi : FA.psi p q = FA.G p q (Sum.inl 0) := by funext i; rfl
    rw [hpsi]; exact (FA_core p q hp hq).1 (Sum.inl 0)
  refine staged hcore (stagedHyp_of_floor 1 ?_ (FA_floor p q hp hq))
  intro i
  unfold FA.psi FA.A0
  split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega

end ExactGames.Skel
