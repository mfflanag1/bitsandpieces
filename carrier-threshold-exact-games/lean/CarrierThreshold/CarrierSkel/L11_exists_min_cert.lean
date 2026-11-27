import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L11: `exists_min_cert`

Group: cert. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- A certificate of minimal support size exists (used to pick a vertex of the η-dual).

**Proof hint.** Classical. Let `P k := ∃ μ lam wt, IsCert S s γ μ lam wt ∧ suppCard lam wt = k`; `P` holds for
some `k`. Take `Nat.find`; minimality is `Nat.find_min'`. -/
theorem exists_min_cert {n : ℕ} {S : Finset (Fin n)} {s : Finset (Fin n) → ℝ} {γ : ℝ}
    (h : ∃ μ lam wt, IsCert S s γ μ lam wt) :
    ∃ μ lam wt, IsCert S s γ μ lam wt ∧
      ∀ μ' lam' wt', IsCert S s γ μ' lam' wt' → suppCard lam wt ≤ suppCard lam' wt' := by
  classical
  have hP : ∃ m, ∃ μ lam wt, IsCert S s γ μ lam wt ∧ suppCard lam wt = m := by
    obtain ⟨μ, lam, wt, hc⟩ := h
    exact ⟨_, μ, lam, wt, hc, rfl⟩
  obtain ⟨μ, lam, wt, hc, hm⟩ := Nat.find_spec hP
  refine ⟨μ, lam, wt, hc, fun μ' lam' wt' hc' => ?_⟩
  have hle := Nat.find_min' hP ⟨μ', lam', wt', hc', rfl⟩
  rw [hm]
  exact hle

end CarrierSkel
