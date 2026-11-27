import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L05_bit_iff_mem
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L20_reach_sound

/-!
# Lemma L21: `dom_sound`

Group: dom. Uses: `bit_iff_mem` (L05_bit_iff_mem), `fin5_facts` (L10_fin5_facts), `reach_sound` (L20_reach_sound).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (i): if `a` is dominated by `b` at `S` then `τ_a(S) ≤ τ_b(S)` on `K_j`.

**Proof hint.** `unfold dom at h`: `reach_sound` gives `v^a(S) ≤ v^b(S)`. Unfold `tau`. If `istar ∉ ofMask S` the shift terms vanish. If `istar ∈ ofMask S` (`bit_iff_mem`), `gge j a b = true`, which gives `G_b ≤ G_a`: `a = b`; or `a` a sink and `b` a source, then `hP1` at `U = univ` on the arc `(⟨b,_⟩, ⟨a-2,_⟩)` (`subset_univ`); or `a = 1 - j`, `b = j`, then `hG` (`fin5_facts`). Conclude with `linarith`. -/
theorem dom_sound (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (istar : Fin 5) (j : Fin 2)
    (v : Fin 5 → Finset (Fin 5) → ℝ) (hP1 : (k23 v (topoOf Bm)).P1)
    (hP2 : (k23 v (topoOf Bm)).P2) (hG : v (r j) univ ≤ v (r j.rev) univ)
    (S a b : ℕ) (hS : S < 32) (ha : a < 5) (hb : b < 5)
    (h : dom Bm istar.val j.val S a b = true) :
    tau v istar j (fin5 a) (ofMask S) ≤ tau v istar j (fin5 b) (ofMask S) := by
  unfold dom at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hr, hg⟩ := h
  have hv := reach_sound Bm hB v hP1 hP2 S hS 4 a b hr
  unfold tau
  by_cases hi : istar ∈ ofMask S
  · have hbit : bit S istar.val = true := (bit_iff_mem S istar.val istar.isLt).mpr hi
    have hgge : gge j.val a b = true := by
      simpa [hbit] using hg
    have hGb : v (fin5 b) univ ≤ v (fin5 a) univ := by
      unfold gge at hgge
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgge
      rcases hgge with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩
      · have := Nat.eq_of_beq_eq_true h1
        subst this; exact le_refl _
      · have e1 : fin5 b = r ⟨b, by omega⟩ := Fin.ext (by simp [fin5, r]; omega)
        have e2 : fin5 a = q ⟨a - 2, by omega⟩ := Fin.ext (by simp [fin5, q]; omega)
        rw [e1, e2]
        exact hP1 (⟨b, by omega⟩, ⟨a - 2, by omega⟩) univ (subset_univ _)
      · have h1' := Nat.eq_of_beq_eq_true h1
        have h2' := Nat.eq_of_beq_eq_true h2
        have e1 : fin5 b = r j := Fin.ext (by simp [fin5, r]; omega)
        have e2 : fin5 a = r j.rev := Fin.ext (by
          simp only [fin5, r, Fin.rev]; have := j.isLt; omega)
        rw [e1, e2]; exact hG
    simp only [hi, if_true, mul_one]
    linarith
  · simp only [hi, if_false, mul_zero, sub_zero]
    exact hv

end Selector
