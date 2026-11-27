import MonotoneSelector.Selector.Defs

/-!
# Lemma L39: `envStar_eq_tau`

Group: env. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "Cases": expanding the maximum in `W_{i*}`.

**Proof hint.** `unfold BlockFamily.envStar; rw [if_neg h1, if_neg h2]`; `obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty _`; `refine ⟨a, ?_⟩`; `rw [ha, hg]`; `simp [tau, BlockFamily.G, k23]`. -/
theorem envStar_eq_tau (v : Fin 5 → Finset (Fin 5) → ℝ) (Bl : Fin 2 → Fin 3 → Finset (Fin 5))
    (istar : Fin 5) (j : Fin 2) (hg : (k23 v Bl).gmin = v (r j) univ) (S : Finset (Fin 5))
    (h1 : S ≠ univ) (h2 : S ≠ ∅) : ∃ a, (k23 v Bl).envStar istar S = tau v istar j a S := by
  unfold BlockFamily.envStar
  rw [if_neg h1, if_neg h2]
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Fin 5)).Nonempty)
    (fun k => (k23 v Bl).v k S - ((k23 v Bl).G k - (k23 v Bl).gmin) * (if istar ∈ S then 1 else 0))
  refine ⟨a, ?_⟩
  rw [ha, hg]
  simp [tau, BlockFamily.G, k23]

end Selector
