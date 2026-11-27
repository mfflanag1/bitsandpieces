import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L25_checkCases_sound

/-!
# Lemma L26: `checkVerts_sound`

Group: walk. Uses: `checkCases_sound` (L25_checkCases_sound).
-/

namespace Selector

open Finset PaddingHC

/-- verifier steps (3)-(4) for a list of vertices.

**Proof hint.** Induction on `vs` generalizing `cs`; in the cons case split the `match` on `checkCases ..` (`none` gives `false = true`); the head vertex by `checkCases_sound`, the tail by the IH at `rest`. -/
theorem checkVerts_sound (Bm : List ℕ) (istar j : ℕ) (tbl : List (List ℕ))
    (vs : List (List (ℕ × ℕ × ℕ))) (cs : List (List ℕ))
    (h : checkVerts Bm istar j tbl vs cs = true) :
    ∀ lam ∈ vs, ∀ ch ∈ reqChoices tbl lam, ∃ c, certOK Bm istar j lam ch c = true := by
  induction vs generalizing cs with
  | nil => intro lam hl; simp at hl
  | cons l vs ih =>
    intro lam hl ch hch
    simp only [checkVerts] at h
    cases hcc : checkCases Bm istar j l (reqChoices tbl l) cs with
    | none => rw [hcc] at h; simp at h
    | some rest =>
      rw [hcc] at h
      rcases List.mem_cons.1 hl with rfl | hl
      · exact checkCases_sound Bm istar j lam _ cs rest hcc ch hch
      · exact ih rest h lam hl ch hch

end Selector
