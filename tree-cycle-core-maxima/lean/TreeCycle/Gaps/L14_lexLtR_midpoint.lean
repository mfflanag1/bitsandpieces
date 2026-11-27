import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L13_lexLtR_sortedUp_of_threshold

/-!
# Gaps lemma L14: `lexLtR_midpoint`

Group: realgen. Difficulty guess: hard. Uses: `lexLtR_sortedUp_of_threshold` (L13_lexLtR_sortedUp_of_threshold).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L14_lexLtR_midpoint.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Uniqueness step of the leximin point (paper l. 310–311: "unique because the average of two distinct maximisers would be strictly better"): if `x ≠ y` have the same sorted vector, their midpoint has a strictly larger one.

**Proof hint.** Let `D = univ.filter (fun i => x i ≠ y i)` (nonempty) and `t = D.inf' _ (fun i => min (x i) (y i))`, attained at `i₀ ∈ D` (`Finset.exists_mem_eq_inf'`). Put `z i = (x i + y i)/2`. For `i ∈ D`, `x i, y i ≥ t` and they differ, so `z i > t`; for `i ∉ D`, `z i = x i = y i`. Hence `z i < t → x i = z i`, `x i < t → z i = x i`, `z i ≤ t → x i ≤ t`. If `x i₀ = t` then `x i₀ ≤ t < z i₀` and `lexLtR_sortedUp_of_threshold e z x t` gives the claim. Otherwise `y i₀ = t < x i₀`; the same argument with `y` gives `LexLtR (sortedUpR e y) (sortedUpR e z)`; rewrite with `hs`. -/
theorem lexLtR_midpoint {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) {x y : ι → ℝ}
    (hxy : x ≠ y) (hs : sortedUpR e x = sortedUpR e y) :
    LexLtR (sortedUpR e x) (sortedUpR e fun i => (x i + y i) / 2) := by
  classical
  have hDne : (univ.filter fun i => x i ≠ y i).Nonempty := by
    by_contra h
    apply hxy
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀D, hi₀⟩ :=
    Finset.exists_mem_eq_inf' hDne (fun i => min (x i) (y i))
  have hD0 : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀D).2
  have hlow : ∀ i, x i ≠ y i → min (x i₀) (y i₀) ≤ min (x i) (y i) := by
    intro i h
    have h1 : (univ.filter fun i => x i ≠ y i).inf' hDne (fun i => min (x i) (y i))
        ≤ min (x i) (y i) :=
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have h2 : min (x i₀) (y i₀) = (univ.filter fun i => x i ≠ y i).inf'
        hDne (fun i => min (x i) (y i)) := hi₀.symm
    rw [h2]
    exact h1
  have hkey : ∀ i, (x i = y i ∧ (x i + y i) / 2 = x i) ∨
      (min (x i₀) (y i₀) < (x i + y i) / 2 ∧ min (x i₀) (y i₀) ≤ x i ∧
        min (x i₀) (y i₀) ≤ y i) := by
    intro i
    by_cases h : x i = y i
    · exact Or.inl ⟨h, by rw [h]; ring⟩
    · right
      have hm := hlow i h
      have hlt : min (x i) (y i) < (x i + y i) / 2 := by
        rcases lt_or_gt_of_ne h with h' | h'
        · rw [min_eq_left h'.le]; linarith
        · rw [min_eq_right h'.le]; linarith
      exact ⟨lt_of_le_of_lt hm hlt, le_trans hm (min_le_left _ _),
        le_trans hm (min_le_right _ _)⟩
  have hjt : min (x i₀) (y i₀) < (x i₀ + y i₀) / 2 := by
    rcases hkey i₀ with ⟨h1, -⟩ | ⟨h1, -, -⟩
    · exact absurd h1 hD0
    · exact h1
  rcases le_total (x i₀) (y i₀) with hc | hc
  · have htmin : min (x i₀) (y i₀) = x i₀ := min_eq_left hc
    refine lexLtR_sortedUp_of_threshold e (fun i => (x i + y i) / 2) x
      (min (x i₀) (y i₀)) ?_ ?_ ?_ i₀ (htmin.symm.le) hjt
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
  · have htmin : min (x i₀) (y i₀) = y i₀ := min_eq_right hc
    have hres := lexLtR_sortedUp_of_threshold e (fun i => (x i + y i) / 2) y
      (min (x i₀) (y i₀)) ?_ ?_ ?_ i₀ (htmin.symm.le) hjt
    · rw [hs]
      exact hres
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
    · intro i hi
      rcases hkey i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith

end TriMarket.Gaps
