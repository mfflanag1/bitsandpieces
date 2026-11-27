import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L44: `reindex_raise`

Group: hier. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private lemma raise_inj {k m : ℕ} (j : Fin k) {H1 H2 : Cfg k m} {o : Fin m} (h1 : o ∉ H1 j)
    (h2 : o ∉ H2 j) (hr : raise H1 j o = raise H2 j o) : H1 = H2 := by
  funext i
  by_cases hi : i = j
  · rw [hi]
    have hj := congrFun hr j
    simp only [raise, Function.update_self] at hj
    have := congrArg (fun s => Finset.erase s o) hj
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · have := congrFun hr i
    simpa [raise, Function.update_of_ne hi] using this

/-- The map `(H, o) ↦ (raise H j o, o)`, `o ∉ H j`, is a bijection onto `{(H', o) : o ∈ H' j}` (paper l. 1945–1947).

**Proof hint.** Push the `if` inside (`sum_ite`/`sum_filter`), use `Finset.sum_sigma'` on both sides and `Finset.sum_bij'` with inverse `(H', o) ↦ (Function.update H' j ((H' j).erase o), o)`. Facts: `raise` sets `H j` to `insert o (H j)` (`Function.update_self`), `erase_insert`, `insert_erase`, `Function.update_eq_self`, `card_insert_of_notMem`, `card_erase_of_mem`. -/
theorem reindex_raise {k m : ℕ} (j : Fin k) (h : ℕ) (f : Cfg k m → Fin m → ℝ) :
    ∑ H : Cfg k m, ∑ o ∈ univ \ H j, (if (H j).card = h then f (raise H j o) o else 0) =
      ∑ H : Cfg k m, ∑ o ∈ H j, (if (H j).card = h + 1 then f H o else 0) := by
  have e1 : ∑ H : Cfg k m, ∑ o ∈ univ \ H j, (if (H j).card = h then f (raise H j o) o else 0) =
      ∑ x ∈ (univ : Finset (Cfg k m)).sigma (fun H => univ \ H j),
        (if (x.1 j).card = h then f (raise x.1 j x.2) x.2 else 0) :=
    (Finset.sum_sigma' _ _ _)
  have e2 : ∑ H : Cfg k m, ∑ o ∈ H j, (if (H j).card = h + 1 then f H o else 0) =
      ∑ x ∈ (univ : Finset (Cfg k m)).sigma (fun H => H j),
        (if (x.1 j).card = h + 1 then f x.1 x.2 else 0) :=
    (Finset.sum_sigma' _ _ _)
  rw [e1, e2]
  refine Finset.sum_bij_ne_zero (fun x _ _ => (⟨raise x.1 j x.2, x.2⟩ : Σ _ : Cfg k m, Fin m))
    ?_ ?_ ?_ ?_
  · rintro ⟨H, o⟩ _ _
    simp [raise, Finset.mem_sigma]
  · rintro ⟨H1, o1⟩ h11 _ ⟨H2, o2⟩ h21 _ hEq
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at h11 h21
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    obtain ⟨hr, rfl⟩ := hEq
    have hH : H1 = H2 := raise_inj j h11 h21 hr
    subst hH
    rfl
  · rintro ⟨H', o⟩ hmem hne
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hmem
    have hcard : (H' j).card = h + 1 := by
      by_contra hc
      apply hne
      simp [hc]
    have hfo : f H' o ≠ 0 := by
      intro h0
      apply hne
      simp [hcard, h0]
    have hraise : raise (Function.update H' j ((H' j).erase o)) j o = H' := by
      unfold raise
      rw [Function.update_idem, Function.update_self, Finset.insert_erase hmem,
        Function.update_eq_self]
    refine ⟨⟨Function.update H' j ((H' j).erase o), o⟩, ?_, ?_, ?_⟩
    · simp [Finset.mem_sigma]
    · simp [Function.update_self, Finset.card_erase_of_mem hmem, hcard, hraise, hfo]
    · simp only [hraise]
  · rintro ⟨H, o⟩ h1 _
    have h1' : o ∉ H j := by simpa [Finset.mem_sigma] using h1
    have hc : (raise H j o j).card = (H j).card + 1 := by
      simp [raise, Finset.card_insert_of_notMem h1']
    simp only [hc]
    by_cases hH : (H j).card = h
    · simp [hH, show (H j).card + 1 = h + 1 by omega]
    · simp [hH, show (H j).card + 1 ≠ h + 1 by omega]

end Withholding.Skel
