import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L25: `h1_setup`

Group: sec5. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Section 5.1 (l. 707–711): facts at a cut `(L, {r})`.

**Proof hint.** From `hcut = ⟨_, _, hH, hlt⟩`: `{r} = Lᶜ`, so `r ∉ L` and `insert r L = univ` (`ext`; `Finset.mem_compl`). `0 ≤ φ i` is `nonneg_of_core`; `φ i < φ r` is `hlt i hi r (mem_singleton_self r)`; `0 < φ r` from any `i ∈ L` (`hcut.1`). Not tight: `v {r} = 0 < φ r = xs φ {r}`. -/
theorem h1_setup {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hz : ZeroNormalized v)
    (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n} (hcut : IsCut φ L {r}) :
    r ∉ L ∧ insert r L = univ ∧ (∀ i ∈ L, 0 ≤ φ i ∧ φ i < φ r) ∧ 0 < φ r ∧ ¬ Tight v φ {r} := by
  have hcomp : ∀ i, i ∈ L ∨ i = r := by
    intro i
    by_contra h
    push_neg at h
    have hi : i ∈ ({r} : Finset (Fin n)) := by
      rw [hcut.2.2.1]
      exact mem_compl.mpr h.1
    exact h.2 (mem_singleton.mp hi)
  have hrL : r ∉ L := by
    intro h
    have hr : r ∈ ({r} : Finset (Fin n)) := mem_singleton_self r
    rw [hcut.2.2.1] at hr
    exact (mem_compl.mp hr) h
  have hall : ∀ i ∈ L, 0 ≤ φ i ∧ φ i < φ r := fun i hi =>
    ⟨nonneg_of_core hz hφ i, hcut.2.2.2 i hi r (mem_singleton_self r)⟩
  have hpos : 0 < φ r := by
    obtain ⟨i, hi⟩ := hcut.1
    have := hall i hi
    linarith [this.1, this.2]
  refine ⟨hrL, ?_, hall, hpos, ?_⟩
  · ext i
    simp only [mem_insert, mem_univ, iff_true]
    exact (hcomp i).symm
  · intro h
    have h1 : xs φ {r} = φ r := by simp [xs]
    have h2 : xs φ {r} = v {r} := h
    have h3 : v {r} = 0 := hz r
    linarith

end ExactGames.Skel
