import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L42: `normal_identity`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- (`eq:normal`) (l. 1059–1069), with Lemma 7.2 (rigidity): for `z ∈ Core(v)`, `z(T) - φ(T) = ⟨ν^T, z_L - φ_L⟩`.

**Proof hint.** `rigidity hs.lmin.1` (with `insert g Q = (insert f P)ᶜ` from `split_basic`, `hs.tight1`, `hs.tight2`) gives `Tight v z (insert f P)` and `(insert g Q)`, so `z f - φ f = -(xs z P - xs φ P)` and `z g - φ g = -(xs z Q - xs φ Q)` (`Finset.sum_insert`, `f ∉ P`, `g ∉ Q`). Split `T` as in `ext_tangent` (or use `ext_tangent`: `xs (extL P Q f g (z - φ)) T = nuPair …` and `extL … (z - φ) = z - φ` pointwise). -/
theorem normal_identity {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {z : Fin n → ℝ} (hz : z ∈ Core v)
    (T : Finset (Fin n)) : xs z T - xs φ T = nuPair P Q f g T (fun i => z i - φ i) := by
  obtain ⟨hfL, hgL, hH, -, -, -, -, -, -, hfP, hfQ, hgP, hgQ, hcompl⟩ := split_basic hs
  have hfg : f ≠ g := hs.fg
  have hzT := (rigidity hs.lmin.1 hcompl hs.tight1 hs.tight2).2 z hz
  have t1 : xs z (insert f P) = v (insert f P) := hzT.1
  have t2 : xs φ (insert f P) = v (insert f P) := hs.tight1
  have t3 : xs z (insert g Q) = v (insert g Q) := hzT.2
  have t4 : xs φ (insert g Q) = v (insert g Q) := hs.tight2
  unfold xs at t1 t2 t3 t4
  rw [Finset.sum_insert hfP] at t1 t2
  rw [Finset.sum_insert hgQ] at t3 t4
  have hzf : z f - φ f = -∑ i ∈ P, (z i - φ i) := by
    simp only [Finset.sum_sub_distrib]; linarith
  have hzg : z g - φ g = -∑ i ∈ Q, (z i - φ i) := by
    simp only [Finset.sum_sub_distrib]; linarith
  have hpt : ∀ k, extL P Q f g (fun i => z i - φ i) k = z k - φ k := by
    intro k
    by_cases hkf : k = f
    · rw [hkf]; unfold extL; rw [if_pos rfl]
      show -∑ i ∈ P, (z i - φ i) = z f - φ f
      linarith
    · by_cases hkg : k = g
      · rw [hkg]; unfold extL; rw [if_neg (Ne.symm hfg), if_pos rfl]
        show -∑ i ∈ Q, (z i - φ i) = z g - φ g
        linarith
      · by_cases hkPQ : k ∈ P ∪ Q
        · unfold extL; rw [if_neg hkf, if_neg hkg, if_pos hkPQ]
        · exfalso
          have hkL : k ∉ L := by rw [← hs.union]; exact hkPQ
          have hk2 : k ∈ ({f, g} : Finset (Fin n)) := (Finset.ext_iff.mp hH k).2 (Finset.mem_compl.mpr hkL)
          rcases Finset.mem_insert.mp hk2 with h | h
          · exact hkf h
          · exact hkg (Finset.mem_singleton.mp h)
  have hdec : ∀ k, z k - φ k = (if k ∈ P ∪ Q then z k - φ k else 0) +
      (if k = f then z f - φ f else 0) + (if k = g then z g - φ g else 0) := by
    intro k
    by_cases hkf : k = f
    · have hfPQ : f ∉ P ∪ Q := by simp [hfP, hfQ]
      rw [hkf, if_neg hfPQ, if_pos rfl, if_neg hfg]; ring
    · by_cases hkg : k = g
      · have hgPQ : g ∉ P ∪ Q := by simp [hgP, hgQ]
        rw [hkg, if_neg hgPQ, if_neg (Ne.symm hfg), if_pos rfl]; ring
      · by_cases hkPQ : k ∈ P ∪ Q
        · rw [if_pos hkPQ, if_neg hkf, if_neg hkg]; ring
        · exfalso
          have hkL : k ∉ L := by rw [← hs.union]; exact hkPQ
          have hk2 : k ∈ ({f, g} : Finset (Fin n)) := (Finset.ext_iff.mp hH k).2 (Finset.mem_compl.mpr hkL)
          rcases Finset.mem_insert.mp hk2 with h | h
          · exact hkf h
          · exact hkg (Finset.mem_singleton.mp h)
  have hsum : ∑ i ∈ T, (z i - φ i) = ∑ i ∈ T, (if i ∈ P ∪ Q then z i - φ i else 0) +
      (if f ∈ T then z f - φ f else 0) + (if g ∈ T then z g - φ g else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => hdec i)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  unfold xs nuPair
  rw [← Finset.sum_sub_distrib, hsum, Finset.sum_ite_mem, hzf, hzg]
  split_ifs <;> ring
end ExactGames.Skel
