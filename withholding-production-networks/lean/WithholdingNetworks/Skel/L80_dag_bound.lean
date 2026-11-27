import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L47_hierarchy
import WithholdingNetworks.Skel.L78_dag_cov
import WithholdingNetworks.Skel.L79_dagProf_raise
import WithholdingNetworks.Skel.L71_dag_T_le
import WithholdingNetworks.Skel.L74_dag_T_eq
import WithholdingNetworks.Skel.L50_ET_eq
import WithholdingNetworks.Skel.L51_Tcal_le

/-!
# Lemma L80: `dag_bound`

Group: dag. Difficulty guess: medium. Uses: `hierarchy` (L47_hierarchy), `dag_cov` (L78_dag_cov), `dagProf_raise` (L79_dagProf_raise), `dag_T_le` (L71_dag_T_le), `dag_T_eq` (L74_dag_T_eq), `ET_eq` (L50_ET_eq), `Tcal_le` (L51_Tcal_le).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private def meEquiv (m R : ℕ) : ME m R ≃ Fin R ⊕ (Fin R × Fin m) ⊕ Fin m ⊕ (Fin m × Fin R) ⊕ Fin R where
  toFun
    | .sl s => .inl s
    | .lu s j => .inr (.inl (s, j))
    | .uv j => .inr (.inr (.inl j))
    | .vr j t => .inr (.inr (.inr (.inl (j, t))))
    | .rs t => .inr (.inr (.inr (.inr t)))
  invFun
    | .inl s => .sl s
    | .inr (.inl (s, j)) => .lu s j
    | .inr (.inr (.inl j)) => .uv j
    | .inr (.inr (.inr (.inl (j, t)))) => .vr j t
    | .inr (.inr (.inr (.inr t))) => .rs t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with s | ⟨s, j⟩ | j | ⟨j, t⟩ | t <;> rfl

private theorem me_sum_80 {m R : ℕ} (g : ME m R → ℝ) :
    ∑ x, g x = ∑ s, g (.sl s) + ∑ s, ∑ j, g (.lu s j) + ∑ j, g (.uv j)
      + ∑ j, ∑ t, g (.vr j t) + ∑ t, g (.rs t) := by
  rw [← Equiv.sum_comp (meEquiv m R).symm g]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [meEquiv, Equiv.coe_fn_symm_mk, add_assoc]

/-- Appendix E, eqs. (`dag:transport`) and (`dag:mean`): every admissible rule on the network has factor `κ` with `A ≤ max{1+α, m/R} κ 𝒯`, and `𝒯 ≤ m[1 + d0 e^{-k/Z}]`.

**Proof hint.** `hierarchy` with `x = midPay y`, `Q = auxPay y`, `c = m/R`, `Tf = Tv`. Coverage: `dag_cov`. DP: `dagProf_raise` and `hy.dp`. Budget: `Σ_i Σ_j midPay + auxPay = Σ_e y` (split `univ` by `isMid`: `Finset.sum_filter_add_sum_filter_not`, middle edges are `(i, uv j)`), `hf`, and `dagWorth ≤ Tv` (`dag_T_le`) with `κ ≥ 0` (from `hf` and coverage at any profile with positive worth, e.g. `dag_T_eq`, or derive `κ ≥ 1` as in `factor_ge_one`). `ET_eq`; the second claim is `Tcal_le` with `p_0 = 1/Z`. -/
theorem dag_bound {k m R : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m) (hR : 1 ≤ R)
    (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α) (y : (DE k m R → ℝ) → DE k m R → ℝ) (κ : ℝ)
    (hy : AdmissibleS dagWorth y) (hf : FactorS dagWorth y κ) :
    Aval d0 m ≤ max (1 + α) ((m : ℝ) / R) * κ * Tcal d0 m k (Aval d0 m / α) ∧
      Tcal d0 m k (Aval d0 m / α) ≤ m * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 (Aval d0 m / α) 0))) := by
  have hk0 : 0 < k := by omega
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hdm : (d0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have hbnn : ∀ H : Cfg k m, ∀ e, 0 ≤ dagProf (R := R) H e := by
    intro H
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [dagProf] <;>
      first | positivity | (split_ifs <;> positivity)
  have hApos : 0 < Aval d0 m := by
    unfold Aval
    nlinarith
  have hA_pos : 0 < Aval d0 m / α := div_pos hApos hα
  -- kappa is nonnegative: test the factor bound at the empty configuration
  have hκ : 0 ≤ κ := by
    set H0 : Cfg k m := fun _ => ∅ with hH0
    have hH0c : ∀ i, (H0 i).card < m := fun i => by simp [hH0]; omega
    have hW : dagWorth (dagProf (R := R) H0) univ = Tv H0 := dag_T_eq hm1 hR H0 hH0c
    have hTpos : 0 < Tv H0 := by
      unfold Tv
      have := (Nat.cast_nonneg (minType H0) : (0 : ℝ) ≤ minType H0)
      nlinarith
    have hfH := hf (dagProf (R := R) H0) (hbnn H0)
    have hnn : 0 ≤ ∑ o, y (dagProf (R := R) H0) o := Finset.sum_nonneg (fun o _ => hy.nonneg _ (hbnn H0) o)
    rw [hW] at hfH
    by_contra hneg
    push_neg at hneg
    have : κ * Tv H0 < 0 := mul_neg_of_neg_of_pos hneg hTpos
    linarith
  -- budget identity: middle payments plus auxiliary payments are the total payment
  have hbudget : ∀ H : Cfg k m, ∑ j, ∑ o, midPay y H j o + auxPay y H = ∑ e, y (dagProf (R := R) H) e := by
    intro H
    unfold auxPay
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun e => isMid e)]
    congr 1
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [me_sum_80]
      try dsimp only
      have z1 : ∑ s, (if isMid (i, (ME.sl s : ME m R)) then y (dagProf (R := R) H) (i, .sl s) else 0) = 0 :=
        Finset.sum_eq_zero (fun s _ => if_neg (fun h => h))
      have z2 : ∑ s, ∑ j, (if isMid (i, (ME.lu s j : ME m R)) then y (dagProf (R := R) H) (i, .lu s j) else 0) = 0 :=
        Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun j _ => if_neg (fun h => h)))
      have z4 : ∑ j, ∑ t, (if isMid (i, (ME.vr j t : ME m R)) then y (dagProf (R := R) H) (i, .vr j t) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun t _ => if_neg (fun h => h)))
      have z5 : ∑ t, (if isMid (i, (ME.rs t : ME m R)) then y (dagProf (R := R) H) (i, .rs t) else 0) = 0 :=
        Finset.sum_eq_zero (fun t _ => if_neg (fun h => h))
      have z3 : ∑ j, (if isMid (i, (ME.uv j : ME m R)) then y (dagProf (R := R) H) (i, .uv j) else 0) =
          ∑ j, y (dagProf (R := R) H) (i, .uv j) :=
        Finset.sum_congr rfl (fun j _ => if_pos trivial)
      rw [z1, z2, z3, z4, z5]
      simp [midPay]
  have hbud : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) →
      ∑ j, ∑ o, midPay y H j o + auxPay y H ≤ κ * Tv H := by
    intro H _
    rw [hbudget H]
    exact (hf (dagProf (R := R) H) (hbnn H)).trans (mul_le_mul_of_nonneg_left (dag_T_le hm1 H) hκ)
  have hdp : ∀ H : Cfg k m, ∀ j o, o ∉ H j → midPay y H j o ≤ midPay y (raise H j o) j o := by
    intro H j o ho
    have heq := (dagProf_raise (R := R) H j o ho).2
    have hval : (1 : ℝ) ≤ dagProf (R := R) (raise H j o) (j, .uv o) := by
      simp only [dagProf, raise, Function.update_apply, if_true]
      split_ifs <;> simp_all
    unfold midPay
    rw [heq]
    exact hy.dp (dagProf (R := R) (raise H j o)) (hbnn (raise H j o)) (j, .uv o) 1 zero_le_one hval
  have hcov : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) →
      Aval d0 m ≤ Aval d0 m * ∑ j ∈ univ.filter (fun j => (H j).card < d0),
          lowS (midPay y H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0),
          (lowS (midPay y H j) (H j) + highS (midPay y H j) (H j)) +
        ((m : ℝ) / R) * auxPay y H :=
    fun H hH => dag_cov hk0 d0 hd0 hm hR y hy H hH
  have hc : (0 : ℝ) ≤ (m : ℝ) / R := by positivity
  have hx : ∀ (H : Cfg k m) (j : Fin k) (o : Fin m), 0 ≤ midPay y H j o :=
    fun H j o => hy.nonneg _ (hbnn H) _
  have hQ : ∀ H : Cfg k m, 0 ≤ auxPay y H := by
    intro H
    unfold auxPay
    exact Finset.sum_nonneg (fun e _ => hy.nonneg _ (hbnn H) e)
  have hier := hierarchy d0 m hm α hα (fun H j o => midPay y H j o) (fun H => auxPay y H)
    Tv ((m : ℝ) / R) κ hc hx hQ hcov hdp hbud
  constructor
  · rw [← ET_eq (k := k) d0 m hm (Aval d0 m / α) hA_pos]
    exact hier
  · exact (Tcal_le (k := k) d0 m hm (Aval d0 m / α) hA_pos).2

end Withholding.Skel
