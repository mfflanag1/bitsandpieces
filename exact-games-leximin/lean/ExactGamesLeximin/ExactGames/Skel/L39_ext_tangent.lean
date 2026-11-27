import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L39: `ext_tangent`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- l. 1073–1074: `d ∈ 𝒟_L` iff its extension `d_f = -d(P)`, `d_g = -d(Q)` lies in the tangent cone; the identity `x(T) = ⟨ν^T, d⟩` of the extension.

**Proof hint.** Fix `T`; split `T = (T ∩ (P ∪ Q)) ∪ (T ∩ {f}) ∪ (T ∩ {g})` using `univ = P ∪ Q ∪ {f, g}` (`split_basic`), `f ≠ g` and `f, g ∉ P ∪ Q`; on `P ∪ Q`, `extL … d k = d k` (`simp [extL]` with `k ≠ f, g`). `univ`: `nuPair univ d = d(P ∪ Q) - d(P) - d(Q) = 0` (`Finset.sum_union hs.disj`). The tangent property follows from the identity and `hd`. -/
theorem ext_tangent {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) (d : Fin n → ℝ) :
    (∀ T, xs (extL P Q f g d) T = nuPair P Q f g T d) ∧ xs (extL P Q f g d) univ = 0 ∧
    (InDL v φ P Q f g d → InTangent v φ (extL P Q f g d)) ∧ ∀ i ∈ L, extL P Q f g d i = d i := by
  obtain ⟨hfL, hgL, -, -, -, -, -, -, -, hfP, hfQ, hgP, hgQ, -⟩ := split_basic hs
  have hfg : f ≠ g := hs.fg
  have hfPQ : f ∉ P ∪ Q := by simp [hfP, hfQ]
  have hgPQ : g ∉ P ∪ Q := by simp [hgP, hgQ]
  have hpt : ∀ k, extL P Q f g d k = (if k ∈ P ∪ Q then d k else 0) +
      (if k = f then -∑ i ∈ P, d i else 0) + (if k = g then -∑ i ∈ Q, d i else 0) := by
    intro k
    by_cases hkf : k = f
    · subst hkf
      simp [extL, hfPQ, hfg]
    · by_cases hkg : k = g
      · subst hkg
        simp [extL, hgPQ, hkf]
      · simp [extL, hkf, hkg]
  have h1 : ∀ T, xs (extL P Q f g d) T = nuPair P Q f g T d := by
    intro T
    unfold xs nuPair
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem]
    split_ifs <;> ring
  have h2 : xs (extL P Q f g d) univ = 0 := by
    rw [h1 univ]
    unfold nuPair
    simp only [Finset.univ_inter, Finset.mem_univ, if_true]
    rw [Finset.sum_union hs.disj]
    ring
  refine ⟨h1, h2, fun hd => ⟨h2, fun T hT hTt => ?_⟩, ?_⟩
  · rw [h1 T]; exact hd T hT hTt
  · intro i hi
    have hiPQ : i ∈ P ∪ Q := by rw [hs.union]; exact hi
    have hif : i ≠ f := fun h => hfL (h ▸ hi)
    have hig : i ≠ g := fun h => hgL (h ▸ hi)
    rw [hpt i]
    simp [hiPQ, hif, hig]

end ExactGames.Skel
