import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L06_farkas_ineq
import CarrierThreshold.CarrierSkel.L07_etaFeasible_iff
import CarrierThreshold.CarrierSkel.L08_cert_of_rows

/-!
# Lemma L09: `eta_farkas`

Group: farkas. Difficulty guess: easy. Uses: `farkas_ineq` (L06_farkas_ineq), `etaFeasible_iff` (L07_etaFeasible_iff), `cert_of_rows` (L08_cert_of_rows).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- LP duality for the η-program (note.md Lemma 5 and Separation step, l. 92–96): if no core
displacement weakly improving `S` gains `γ`, an η-dual certificate of value below `γ μ` exists.

**Proof hint.** `farkas_ineq (etaRows S) (etaRhs s γ)` applies: its hypothesis follows from `h` and
`etaFeasible_iff`. Feed the certificate to `cert_of_rows`. -/
theorem eta_farkas {n : ℕ} (S : Finset (Fin n)) (s : Finset (Fin n) → ℝ) (γ : ℝ)
    (h : ¬ ∃ d, EtaFeasible s S γ d) : ∃ μ lam wt, IsCert S s γ μ lam wt := by
  have h' : ¬ ∃ x : Fin n → ℝ, ∀ k : EtaRow n, etaRhs s γ k ≤ ∑ i, etaRows S k i * x i := by
    rintro ⟨x, hx⟩
    exact h ⟨x, (etaFeasible_iff S s γ x).mpr hx⟩
  obtain ⟨c, hc, h0, hpos⟩ := farkas_ineq (etaRows S) (etaRhs s γ) h'
  exact ⟨c (Sum.inr (Sum.inr 0)), fun T => c (Sum.inl T),
    fun i => if i ∈ S then c (Sum.inr (Sum.inl i)) else 0, cert_of_rows S s γ c hc h0 hpos⟩

end CarrierSkel
