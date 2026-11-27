import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L33: `m2h2_bound`

Group: sec5. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 5.5 for `|H| = 2` (new elementary proof, replacing Lemma 5.4 in this case): with `Δ = z - φ`, `Δ_a < 0`, `z(H) < φ(H)`, a `φ`-tight coalition through `j ∈ H = {f, g}` that omits `b` has trace `{j}`, hence `Δ(T) ≤ Δ_j`.

**Proof hint.** `univ = {a, b, f, g}` (`hcut.2.2.1`: `{f, g} = {a, b}ᶜ`). Let `j'` be the other element of `H`. If `j' ∈ T`: `T ⊆ {a, f, g}` contains `f, g`; `T = {f, g}` contradicts `hH`; `T = {a, f, g}` gives `xs z T - xs φ T = (z a - φ a) + (xs z H - xs φ H) < 0`, but `xs z T ≥ v T = xs φ T` (`hz.2 T`, `hT`). So `j' ∉ T`, `T ⊆ {a, j}` with `j ∈ T`, and `xs z T - xs φ T = (z j - φ j) + [a ∈ T](z a - φ a) ≤ z j - φ j`. Case on `a ∈ T`; `Finset.sum_pair`. -/
theorem m2h2_bound {n : ℕ} {v : Finset (Fin n) → ℝ} {φ z : Fin n → ℝ} (hφ : φ ∈ Core v)
    (hz : z ∈ Core v) {a b f g : Fin n} (hcut : IsCut φ {a, b} {f, g}) (hab : a ≠ b)
    (hfg : f ≠ g) (hza : z a < φ a) (hzH : xs z {f, g} < xs φ {f, g})
    (hH : ¬ Tight v φ {f, g}) {T : Finset (Fin n)} (hT : Tight v φ T) {j : Fin n}
    (hj : j = f ∨ j = g) (hjT : j ∈ T) (hbT : b ∉ T) : xs z T - xs φ T ≤ z j - φ j := by
  have hcomp := hcut.2.2.1
  have haf : a ∉ ({f, g} : Finset (Fin n)) := by
    intro h
    rw [hcomp] at h
    exact (Finset.mem_compl.mp h) (Finset.mem_insert_self a {b})
  have hcov : ∀ x, x = a ∨ x = b ∨ x = f ∨ x = g := by
    intro x
    by_cases hx : x ∈ ({a, b} : Finset (Fin n))
    · rcases Finset.mem_insert.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
    · have hx' : x ∈ ({f, g} : Finset (Fin n)) := by
        rw [hcomp]; exact Finset.mem_compl.mpr hx
      rcases Finset.mem_insert.mp hx' with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))
  have hfa : f ≠ a := fun h => haf (by rw [← h]; exact Finset.mem_insert_self f {g})
  have hga : g ≠ a := fun h => haf (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g))
  have hza' : z a - φ a < 0 := by linarith
  have hnnT : 0 ≤ xs z T - xs φ T := by
    have h1 := hz.2 T
    have h2 : xs φ T = v T := hT
    linarith
  simp only [xs, Finset.sum_pair hfg] at hzH
  by_cases hTa : a ∈ T <;> by_cases hTf : f ∈ T <;> by_cases hTg : g ∈ T
  · -- T = {a, f, g}: then 0 ≤ Δ(T) = Δ_a + Δ(H) < 0
    exfalso
    have hTeq : T = {a, f, g} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact Or.inl h
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · rw [h]; exact hTa
        · rw [h]; exact hTf
        · rw [h]; exact hTg
    rw [hTeq] at hnnT
    simp only [xs, Finset.sum_insert haf, Finset.sum_pair hfg] at hnnT
    linarith
  · -- T = {a, f}
    have hTeq : T = {a, f} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact Or.inl h
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact Or.inr h
        · exact (hTg (by rw [← h]; exact hx)).elim
      · rintro (h | h)
        · rw [h]; exact hTa
        · rw [h]; exact hTf
    have hjf : j = f := by
      rcases hj with h | h
      · exact h
      · exact (hTg (by rw [← h]; exact hjT)).elim
    rw [hTeq, hjf]
    simp only [xs, Finset.sum_pair hfa.symm]
    linarith
  · -- T = {a, g}
    have hTeq : T = {a, g} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact Or.inl h
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact (hTf (by rw [← h]; exact hx)).elim
        · exact Or.inr h
      · rintro (h | h)
        · rw [h]; exact hTa
        · rw [h]; exact hTg
    have hjg : j = g := by
      rcases hj with h | h
      · exact (hTf (by rw [← h]; exact hjT)).elim
      · exact h
    rw [hTeq, hjg]
    simp only [xs, Finset.sum_pair hga.symm]
    linarith
  · -- only a in T among a,f,g: j cannot lie in T
    exfalso
    rcases hj with h | h
    · exact hTf (by rw [← h]; exact hjT)
    · exact hTg (by rw [← h]; exact hjT)
  · -- T = {f, g} is tight: contradicts hH
    exfalso
    have hTeq : T = {f, g} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact (hTa (by rw [← h]; exact hx)).elim
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · rw [h]; exact hTf
        · rw [h]; exact hTg
    exact hH (by rw [← hTeq]; exact hT)
  · -- T = {f}
    have hTeq : T = {f} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact (hTa (by rw [← h]; exact hx)).elim
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact h
        · exact (hTg (by rw [← h]; exact hx)).elim
      · intro h
        rw [h]; exact hTf
    have hjf : j = f := by
      rcases hj with h | h
      · exact h
      · exact (hTg (by rw [← h]; exact hjT)).elim
    rw [hTeq, hjf]
    simp [xs]
  · -- T = {g}
    have hTeq : T = {g} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov x with h | h | h | h
        · exact (hTa (by rw [← h]; exact hx)).elim
        · exact (hbT (by rw [← h]; exact hx)).elim
        · exact (hTf (by rw [← h]; exact hx)).elim
        · exact h
      · intro h
        rw [h]; exact hTg
    have hjg : j = g := by
      rcases hj with h | h
      · exact (hTf (by rw [← h]; exact hjT)).elim
      · exact h
    rw [hTeq, hjg]
    simp [xs]
  · -- T contains none of a, f, g: j cannot lie in T
    exfalso
    rcases hj with h | h
    · exact hTf (by rw [← h]; exact hjT)
    · exact hTg (by rw [← h]; exact hjT)

end ExactGames.Skel
