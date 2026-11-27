import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.L61_restr_facts
import CarrierThreshold.CarrierSkel.L62_sum_padAlloc

/-!
# Lemma L66: `carrierDiffs_pad`

Group: pad. Difficulty guess: medium. Uses: `restr_facts` (L61_restr_facts), `sum_padAlloc` (L62_sum_padAlloc).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Null padding does not change the carrier differences (note.md l. 71: `γ_S` unchanged).

**Proof hint.** `slack (padGame h w) (padAlloc ψ) T = slack w ψ (restr h T)` (`slack`, `padGame`,
`sum_padAlloc`). `⊆`: for `C' ⊆ padSet h S` use `C = restr h C'` (`restr_facts`: `C' = padSet
C`, so `C` is nonempty and `≠ S` by injectivity of `padSet`, `Finset.map_injective`/
`Finset.map_inj`), and `restr ((padSet S)ᶜ ∪ C') = Sᶜ ∪ C`. `⊇`: for `C` use `padSet h C`
(`Finset.map_subset_map`, `Finset.map_nonempty`). -/
theorem carrierDiffs_pad {m n : ℕ} (h : m ≤ n) (w : Finset (Fin m) → ℝ) (ψ : Fin m → ℝ)
    (S : Finset (Fin m)) :
    carrierDiffs (padGame h w) (padAlloc ψ) (padSet h S) = carrierDiffs w ψ S := by
  have hsl : ∀ T : Finset (Fin n), slack (padGame h w) (padAlloc ψ) T = slack w ψ (restr h T) := by
    intro T
    simp only [slack, padGame]
    rw [sum_padAlloc h ψ T]
  have hpc : ∀ C : Finset (Fin m), restr h (padSet h C) = C := (restr_facts h).2.2.1
  ext t
  simp only [carrierDiffs, Set.mem_setOf_eq, hsl, (restr_facts h).2.2.2.1]
  constructor
  · rintro ⟨C', hC', hne, hneS, rfl⟩
    obtain ⟨hCeq, hsub⟩ := (restr_facts h).2.2.2.2 S C' hC'
    refine ⟨restr h C', hsub, ?_, ?_, rfl⟩
    · refine Finset.nonempty_iff_ne_empty.2 (fun he => (Finset.nonempty_iff_ne_empty.1 hne) ?_)
      rw [hCeq, he]
      exact Finset.map_empty _
    · intro he
      apply hneS
      rw [hCeq, he]
  · rintro ⟨C, hC, hne, hneS, rfl⟩
    have hpS := hpc S
    refine ⟨padSet h C, ?_, ?_, ?_, ?_⟩
    · unfold padSet
      exact Finset.map_subset_map.2 hC
    · unfold padSet
      exact Finset.map_nonempty.2 hne
    · intro heq
      apply hneS
      have h1 : restr h (padSet h C) = restr h (padSet h S) := by rw [heq]
      rw [hpc C, hpS] at h1
      exact h1
    · rw [hpc C]

end CarrierSkel
