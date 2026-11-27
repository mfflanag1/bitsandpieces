import ResultsWave1.P6.Skel.Defs

/-! # Lemma L26: `translate_iff` -/

namespace P6.Skel

open Finset P6

/-- **Lemma 2** (l. 207–209), both directions: `w + c` is exact (has a stable core) iff `w` is (has).

**Proof hint.** `have e : translate (translate w c) (-c) = w := by funext S; simp [translate, xs, Finset.sum_neg_distrib]`. Then `⟨⟨fun h => e ▸ isExact_translate (-c) h, isExact_translate c⟩, ⟨fun h => e ▸ hasStableCore_translate (-c) h, hasStableCore_translate c⟩⟩` (rewrite with `e` explicitly if `▸` does not fire). -/
theorem translate_iff {n : ℕ} (w : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    (IsExact (translate w c) ↔ IsExact w) ∧
      (HasStableCore (translate w c) ↔ HasStableCore w) := by
  have e : translate (translate w c) (-c) = w := by
    funext S; simp [translate, xs, Finset.sum_neg_distrib]
  constructor
  · constructor
    · intro h; rw [← e]; exact isExact_translate (-c) h
    · exact isExact_translate c
  · constructor
    · intro h; rw [← e]; exact hasStableCore_translate (-c) h
    · exact hasStableCore_translate c

end P6.Skel
