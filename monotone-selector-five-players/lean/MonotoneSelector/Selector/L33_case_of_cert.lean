import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L04_certOK_sound
import MonotoneSelector.Selector.L17_rowOf_sound
import MonotoneSelector.Selector.L18_evalF_epsForm

/-!
# Lemma L33: `case_of_cert`

Group: case. Uses: `certOK_sound` (L04_certOK_sound), `rowOf_sound` (L17_rowOf_sound), `evalF_epsForm` (L18_evalF_epsForm).
-/

namespace Selector

open Finset PaddingHC

private lemma vok (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) :
    ∀ e ∈ l, e.1 < 32 ∧ 0 < e.2.1 ∧ 0 < e.2.2 := by
  intro e he
  unfold vertexOK at hl
  rw [Bool.and_eq_true] at hl
  have h1 := List.all_eq_true.1 hl.1 e he
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  omega

/-- Section 4.1, "Certificates": a valid certificate gives `ε_{λ,a} ≤ 0` on `K_j`, hence on every family.

**Proof hint.** `cases c` (`certOK _ _ _ _ _ [] = false`). For `D :: es`: `certOK_sound (famVal v x)` with `hrow := fun code ineq f h => rowOf_sound Bm hB j v x hc code ineq f h` gives `0 < D`, the divisibility, and `evalF (epsForm ..) ≤ 0`. `evalF_epsForm` (masks `e.1 ≤ 30 < 32` from `hl`: `vertexOK`, `List.all_eq_true`) rewrites it as `D * (sum - g) ≤ 0`; divide by `D > 0` (`nonpos_of_mul_nonpos_left` or `by_contra; nlinarith`). -/
theorem case_of_cert (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (istar : Fin 5) (j : Fin 2)
    (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ) (hc : ConePoint Bm j v x)
    (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) (chl : List ℕ)
    (hlen : l.length = chl.length) (hch : ∀ a ∈ chl, a < 5) (c : List ℕ)
    (h : certOK Bm istar.val j.val l chl c = true) :
    ((l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1))).sum ≤ v (r j) univ := by
  cases c with
  | nil => simp [certOK] at h
  | cons D es =>
    obtain ⟨hD, hdiv, hle⟩ := certOK_sound (famVal v x) Bm istar.val j.val
      (fun code ineq f h' => rowOf_sound Bm hB j v x hc code ineq f h') l chl D es h
    have hlam : ∀ e ∈ l, e.1 < 32 ∧ 0 < e.2.2 ∧ e.2.2 ∣ D * e.2.1 := fun e he =>
      ⟨(vok l hl e he).1, (hdiv e he).1, (hdiv e he).2⟩
    rw [evalF_epsForm v x istar j D l chl hlen hlam hch] at hle
    have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
    by_contra hn
    push_neg at hn
    have : 0 < (D : ℝ) * (((l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1))).sum - v (r j) univ) := mul_pos hD' (sub_pos.2 hn)
    linarith

end Selector
