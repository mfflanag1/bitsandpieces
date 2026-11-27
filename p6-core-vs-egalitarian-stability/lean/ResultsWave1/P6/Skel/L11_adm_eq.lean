import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L09_mem_adm_of_inOK
import ResultsWave1.P6.Skel.L10_not_mem_adm_of_clsOK

/-! # Lemma L11: `adm_eq` -/

namespace P6.Skel

open Finset P6

/-- If every class of the certificate is correct on `I`, then `A^k` at `t ∈ I` is exactly the set of coalitions declared admissible.

**Proof hint.** `ext S`; `simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]`. If `S = ∅`: neither side holds (`adm` requires `S.Nonempty`: `unfold adm; simp`). If `S.Nonempty`: `by_cases hc : clsOf c S = Cls.isIn`. Yes: `h S hS` with `hc` rewritten is `inOK ..`, apply `mem_adm_of_inOK`. No: `not_mem_adm_of_clsOK (h S hS) hc ht`. -/
theorem adm_eq {I : Itv} {st : State 6 Aff} {c : RoundCert} {t : ℝ}
    (h : ∀ S : Finset (Fin 6), S.Nonempty → clsOK I st c.mw S (clsOf c S) = true)
    (ht : I.Mem t) : adm (vt t) (evalSt st t) = inSet c := by
  ext S
  simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hS : S.Nonempty
  · have h1 := h S hS
    by_cases hc : clsOf c S = Cls.isIn
    · rw [hc] at h1
      have h2 : inOK I st c.mw S = true := h1
      exact ⟨fun _ => ⟨hS, hc⟩, fun _ => mem_adm_of_inOK h2 hS ht⟩
    · constructor
      · intro hm
        exact absurd hm (not_mem_adm_of_clsOK h1 hc ht)
      · intro h'
        exact absurd h'.2 hc
  · have hnot : S ∉ adm (vt t) (evalSt st t) := by
      intro hm
      unfold adm at hm
      exact hS (Finset.mem_filter.1 hm).2.1
    exact ⟨fun hm => absurd hm hnot, fun h' => absurd h'.1 hS⟩

end P6.Skel
