import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L05_bit_iff_mem
import MonotoneSelector.Selector.L07_ofMask_31
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L13_famVal_vkey

/-!
# Lemma L18: `evalF_epsForm`

Group: rows. Uses: `bit_iff_mem` (L05_bit_iff_mem), `ofMask_31` (L07_ofMask_31), `fin5_facts` (L10_fin5_facts), `famVal_vkey` (L13_famVal_vkey).
-/

namespace Selector

open Finset PaddingHC

private theorem evalF_cons' (val : ℕ → ℝ) (e : ℕ × ℤ) (f : Form) :
    evalF val (e :: f) = (e.2 : ℝ) * val e.1 + evalF val f := by
  simp [evalF]

/-- Section 4.1, "Cases": the excess `ε_{λ,a} = Σ_S λ_S τ_{a(S)}(S) - g`, scaled by `D`.

**Proof hint.** Induction on `lam` generalizing `ch` (cases `ch`; mismatched lengths contradict `hlen`). Base: `epsForm _ _ D [] [] = [(vkey j 31, -D)]`, value `-D * v (r j) univ` (`famVal_vkey`, `ofMask_31`, `fin5_facts`). Step `(S, num, den) :: lam`, `a :: ch`: `((D * num / den : ℕ) : ℝ) = D * (num / den)` by `Nat.cast_div` (divisibility from `hlam`, `den ≠ 0`); `bit S istar.val = true ↔ istar ∈ ofMask S` (`bit_iff_mem`); unfold `tau`, split the `if`/`bif`, `simp [evalF]` and `ring`. -/
theorem evalF_epsForm (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ)
    (istar : Fin 5) (j : Fin 2) (D : ℕ) (lam : List (ℕ × ℕ × ℕ)) (ch : List ℕ)
    (hlen : lam.length = ch.length)
    (hlam : ∀ e ∈ lam, e.1 < 32 ∧ 0 < e.2.2 ∧ e.2.2 ∣ D * e.2.1) (hch : ∀ a ∈ ch, a < 5) :
    evalF (famVal v x) (epsForm istar.val j.val D lam ch) =
      D * (((lam.zip ch).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1))).sum - v (r j) univ) := by
  induction lam generalizing ch with
  | nil =>
    cases ch with
    | cons a ch => simp at hlen
    | nil =>
      have f3 := famVal_vkey v x j.val 31 (by omega) (by norm_num)
      rw [(fin5_facts).2.1 j, ofMask_31] at f3
      simp only [epsForm, evalF_cons', List.zip_nil_left, List.map_nil, List.sum_nil, evalF,
        List.map_cons, List.sum_cons]
      rw [f3]
      push_cast
      ring
  | cons e lam ih =>
    obtain ⟨S, num, den⟩ := e
    cases ch with
    | nil => simp at hlen
    | cons a ch =>
      have ih' := ih ch (by simpa using hlen) (fun e he => hlam e (List.mem_cons_of_mem _ he))
        (fun a ha => hch a (List.mem_cons_of_mem _ ha))
      obtain ⟨hS, hden, hdvd⟩ := hlam _ (List.mem_cons_self ..)
      have ha := hch a (List.mem_cons_self ..)
      simp only at hS hden hdvd
      have hden' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      have hw : (((D * num / den : ℕ) : ℤ) : ℝ) = D * ((num : ℝ) / den) := by
        rw [Int.cast_natCast, Nat.cast_div hdvd hden', Nat.cast_mul]
        field_simp
      have f1 := famVal_vkey v x a S ha hS
      have f2 := famVal_vkey v x a 31 ha (by norm_num)
      rw [ofMask_31] at f2
      have f3 := famVal_vkey v x j.val 31 (by omega) (by norm_num)
      rw [(fin5_facts).2.1 j, ofMask_31] at f3
      have hmem := bit_iff_mem S istar.val istar.isLt
      simp only [Fin.eta] at hmem
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      by_cases hb : bit S istar.val = true
      · have hi : istar ∈ ofMask S := hmem.1 hb
        simp only [epsForm, hb, cond_true, evalF_cons', Int.cast_neg]
        rw [ih', f1, f2, f3, hw]
        unfold tau
        rw [if_pos hi]
        ring
      · have hi : istar ∉ ofMask S := fun h => hb (hmem.2 h)
        have hb' : bit S istar.val = false := by simpa using hb
        simp only [epsForm, hb', cond_false, evalF_cons', Int.cast_neg]
        rw [ih', f1, hw]
        unfold tau
        rw [if_neg hi]
        ring

end Selector
