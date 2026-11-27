import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L12_cert_dir
import CarrierThreshold.CarrierSkel.L13_cert_step

/-!
# Lemma L14: `min_cert_indep`

Group: cert. Difficulty guess: easy. Uses: `cert_dir` (L12_cert_dir), `cert_step` (L13_cert_step).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- A certificate of minimal support has linearly independent active columns (it is a vertex:
note.md Lemma 5, l. 92–94).

**Proof hint.** `by_contra hdep`; `cert_dir` gives a direction, `cert_step` a certificate of smaller support,
contradicting `hmin` (`lt_irrefl`/`not_lt`). -/
theorem min_cert_indep {n : ℕ} {S : Finset (Fin n)} {s : Finset (Fin n) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ} (hc : IsCert S s γ μ lam wt)
    (hmin : ∀ μ' lam' wt', IsCert S s γ μ' lam' wt' → suppCard lam wt ≤ suppCard lam' wt')
    (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ) (hSne : S.Nonempty) (hSu : S ≠ univ) :
    IndepCols S lam wt := by
  by_contra hdep
  obtain ⟨a, y, z, hid, hcost, hy, hz, hne⟩ := cert_dir hc hs hγ hSne hSu hdep
  obtain ⟨μ', lam', wt', hc', hlt⟩ := cert_step hc a y z hid hcost hy hz hne
  exact absurd (hmin μ' lam' wt' hc') (not_le.mpr hlt)

end CarrierSkel
