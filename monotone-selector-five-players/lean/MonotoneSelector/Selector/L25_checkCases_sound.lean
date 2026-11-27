import MonotoneSelector.Selector.Defs

/-!
# Lemma L25: `checkCases_sound`

Group: walk. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- verifier step (3): no missing case (lockstep walk).

**Proof hint.** Induction on `chs` generalizing `cs`; cases `cs`. `checkCases _ _ _ _ (ch :: chs) (c :: cs)` is `bif certOK .. ch c then checkCases .. chs cs else none`: if `certOK` is `false`, `h : none = some _`; else the head has witness `c` and the IH covers the tail. `(_ :: _, [])` gives `none`. -/
theorem checkCases_sound (Bm : List ℕ) (istar j : ℕ) (lam : List (ℕ × ℕ × ℕ))
    (chs cs rest : List (List ℕ)) (h : checkCases Bm istar j lam chs cs = some rest) :
    ∀ ch ∈ chs, ∃ c, certOK Bm istar j lam ch c = true := by
  induction chs generalizing cs with
  | nil => intro ch hch; simp at hch
  | cons c0 chs ih =>
    cases cs with
    | nil => simp [checkCases] at h
    | cons c cs =>
      simp only [checkCases] at h
      cases hc : certOK Bm istar j lam c0 c
      · rw [hc] at h; simp at h
      · rw [hc] at h
        simp only [cond_true] at h
        intro ch hch
        rcases List.mem_cons.1 hch with rfl | hch
        · exact ⟨c, hc⟩
        · exact ih cs h ch hch

end Selector
