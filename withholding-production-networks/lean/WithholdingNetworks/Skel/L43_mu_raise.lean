import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L43: `mu_raise`

Group: hier. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- One-owner weight step: `piW s = ((m - |s|)/λ) · piW (insert o s)` for `o ∉ s`, `|s| < d0`. -/
private lemma piW_step (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) (s : Finset (Fin m))
    (o : Fin m) (ho : o ∉ s) (hh : s.card < d0) :
    piW d0 m lam s = (((m : ℝ) - s.card) / lam) * piW d0 m lam (insert o s) := by
  have hc : (insert o s).card = s.card + 1 := Finset.card_insert_of_notMem ho
  have hsm : s.card ≤ m := by omega
  have hle2 : (insert o s).card ≤ d0 := by rw [hc]; omega
  have hph : ph d0 lam (s.card + 1) = ph d0 lam s.card * lam / ((s.card : ℝ) + 1) := by
    unfold ph
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hch : ((m.choose (s.card + 1) : ℕ) : ℝ) * ((s.card : ℝ) + 1) =
      ((m.choose s.card : ℕ) : ℝ) * ((m : ℝ) - s.card) := by
    have h0 := Nat.choose_succ_right_eq m s.card
    have h' : ((m.choose (s.card + 1) * (s.card + 1) : ℕ) : ℝ) =
        ((m.choose s.card * (m - s.card) : ℕ) : ℝ) := by rw [h0]
    push_cast [Nat.cast_sub hsm] at h'
    linarith
  have hC0 : ((m.choose s.card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hsm).ne'
  have hC1 : ((m.choose (s.card + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hlt : (s.card : ℝ) < m := by exact_mod_cast (show s.card < m by omega)
  have hmh : (m : ℝ) - s.card ≠ 0 := (sub_pos.2 hlt).ne'
  have hs1 : (s.card : ℝ) + 1 ≠ 0 := by positivity
  unfold piW
  rw [if_pos hh.le, if_pos hle2, hc, hph]
  field_simp
  linear_combination (ph d0 lam s.card) * hch

/-- Eq. (`eq:transport`) in configuration form: raising one low owner of a type-`h` resource multiplies the weight by `λ/(m-h)`.

**Proof hint.** Only factor `j` changes (`Finset.prod_update_of_mem`/`Function.update_self`, `Fintype.prod_eq_mul_prod_compl`). With `h = |H j| < d0`: `piW (insert o s) = p_{h+1}/C(m,h+1)` and `p_{h+1} = p_h λ/(h+1)` (`Nat.factorial_succ`, `pow_succ`), `C(m,h+1)(h+1) = C(m,h)(m-h)` (`Nat.choose_succ_right_eq`). So `piW s = ((m-h)/λ) piW (insert o s)`; `field_simp`. -/
theorem mu_raise {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) (H : Cfg k m)
    (j : Fin k) (o : Fin m) (ho : o ∉ H j) (hh : (H j).card < d0) :
    mu d0 m lam H = (((m : ℝ) - (H j).card) / lam) * mu d0 m lam (raise H j o) := by
  have hkey := piW_step d0 m hm lam hlam (H j) o ho hh
  have hr : raise H j o j = insert o (H j) := by simp [raise]
  have hrest : ∏ x ∈ univ.erase j, piW d0 m lam (H x) =
      ∏ x ∈ univ.erase j, piW d0 m lam (raise H j o x) :=
    Finset.prod_congr rfl fun x hx => by
      rw [raise, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  unfold mu
  rw [← Finset.mul_prod_erase univ (fun x => piW d0 m lam (H x)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase univ (fun x => piW d0 m lam (raise H j o x)) (Finset.mem_univ j),
    hrest, hr, hkey]
  ring

end Withholding.Skel
