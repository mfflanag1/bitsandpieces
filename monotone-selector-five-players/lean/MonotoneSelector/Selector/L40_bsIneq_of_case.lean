import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L39_envStar_eq_tau

/-!
# Lemma L40: `bsIneq_of_case`

Group: env. Uses: `envStar_eq_tau` (L39_envStar_eq_tau).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "Cases": `Σ λ_S W_{i*}(S) ≤ g` iff every excess `ε_{λ,a} ≤ 0`.

**Proof hint.** Define `ch S := if hS : S ≠ univ ∧ S ≠ ∅ then Classical.choose (envStar_eq_tau .. S hS.1 hS.2) else 0`. Termwise `lam S * W(S) = lam S * τ_{ch S}(S)`: for `S = univ` or `S = ∅`, `lam S = 0` (`hl.2.1`, `hl.2.2.1`); otherwise `Classical.choose_spec`. So `Σ λ W = Σ λ τ_ch ≤ v (r j) univ = gmin = W(N)` (`BSIneq`, `envStar` at `univ` is `gmin`, `hg`). -/
theorem bsIneq_of_case (v : Fin 5 → Finset (Fin 5) → ℝ) (Bl : Fin 2 → Fin 3 → Finset (Fin 5))
    (istar : Fin 5) (j : Fin 2) (hg : (k23 v Bl).gmin = v (r j) univ)
    (lam : Finset (Fin 5) → ℝ) (hl : InLambda lam)
    (h : ∀ ch : Finset (Fin 5) → Fin 5, ∑ S, lam S * tau v istar j (ch S) S ≤ v (r j) univ) :
    BSIneq ((k23 v Bl).envStar istar) lam := by
  classical
  let ch : Finset (Fin 5) → Fin 5 := fun S =>
    if hS : S ≠ univ ∧ S ≠ ∅ then Classical.choose (envStar_eq_tau v Bl istar j hg S hS.1 hS.2) else 0
  have hterm : ∀ S, lam S * (k23 v Bl).envStar istar S = lam S * tau v istar j (ch S) S := by
    intro S
    by_cases hS : S ≠ univ ∧ S ≠ ∅
    · have := Classical.choose_spec (envStar_eq_tau v Bl istar j hg S hS.1 hS.2)
      simp only [ch, dif_pos hS]
      exact congrArg (lam S * ·) this
    · by_cases h1 : S = univ
      · rw [h1, hl.2.2.1]; simp
      · have h2 : S = ∅ := by
          by_contra h2; exact hS ⟨h1, h2⟩
        rw [h2, hl.2.1]; simp
  have hN : (k23 v Bl).envStar istar univ = v (r j) univ := by
    unfold BlockFamily.envStar; simp [hg]
  unfold BSIneq
  rw [hN]
  calc ∑ S, lam S * (k23 v Bl).envStar istar S = ∑ S, lam S * tau v istar j (ch S) S :=
        Finset.sum_congr rfl (fun S _ => hterm S)
    _ ≤ _ := h ch

end Selector
