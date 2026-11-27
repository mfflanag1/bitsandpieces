import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L70_module_flow
import WithholdingNetworks.Skel.L66_maxFlow_spec

/-!
# Lemma L71: `dag_T_le`

Group: dag. Difficulty guess: medium. Uses: `module_flow` (L70_module_flow), `maxFlow_spec` (L66_maxFlow_spec).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`dag:value`), upper bound: the middle cut of each module bounds the flow, so `T ≤ m + (m-1) min_i h_i`.

**Proof hint.** For a feasible flow `f` and every `i`, `flowVal = Σ_j f(i, uv j) ≤ Σ_j dagProf H (i, uv j) = m + (m-1)|H i|` (`module_flow`, `f ≤ cap`; the profile sum as in `leoS_cfg`). Hence `flowVal ≤ Tv H` (`minType` attained at some `i`, `Finset.exists_mem_eq_inf'`), and `maxFlow_spec` (`cap ≥ 0` since `m ≥ 1`). -/
theorem dag_T_le {k m R : ℕ} [NeZero k] (hm : 1 ≤ m) (H : Cfg k m) :
    dagWorth (dagProf (R := R) H) univ ≤ Tv H := by
  have hcap : ∀ e, 0 ≤ dagProf (R := R) H e := by
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [dagProf] <;> first | positivity | (split_ifs <;> positivity)
  unfold dagWorth
  refine (maxFlow_spec dtl dhd dsrc dsnk (dagProf (R := R) H) hcap univ).2 (Tv H) ?_
  intro f hf
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun j => (H j).card)
  have hmin : minType H = (H i).card := hi
  have hsum : ∑ j, dagProf (R := R) H (i, .uv j) = (m : ℝ) + ((m : ℝ) - 1) * ((H i).card : ℝ) := by
    have hj : ∀ j, dagProf (R := R) H (i, .uv j) = 1 + ((m : ℝ) - 1) * (if j ∈ H i then 1 else 0) := by
      intro j
      simp only [dagProf]
      split_ifs <;> ring
    rw [sum_congr rfl (fun j _ => hj j), sum_add_distrib, ← mul_sum, sum_boole]
    simp
  rw [module_flow (dagProf (R := R) H) univ f hf i]
  calc ∑ j, f (i, .uv j) ≤ ∑ j, dagProf (R := R) H (i, .uv j) :=
        sum_le_sum fun j _ => hf.le_cap _
    _ = (m : ℝ) + ((m : ℝ) - 1) * ((H i).card : ℝ) := hsum
    _ = Tv H := by unfold Tv; rw [hmin]

end Withholding.Skel
