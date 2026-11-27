import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L71_dag_T_le
import WithholdingNetworks.Skel.L73_dag_coalition

/-!
# Lemma L74: `dag_T_eq`

Group: dag. Difficulty guess: easy. Uses: `dag_T_le` (L71_dag_T_le), `dag_coalition` (L73_dag_coalition).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`dag:value`): `T = m + (m-1) min_i h_i` at the profile of every configuration with types `< m`.

**Proof hint.** `≤` is `dag_T_le`. `≥`: `dag_coalition` with `S = univ`, `J i = univ`, fans `σ = τ = 0` (`R ≥ 1`), `V = Tv H`: `Σ_j γ_{ij} = m + (m-1)|H i| ≥ V`, and `V ≤ m + (m-1)(m-1) ≤ m² ` (types `≤ m - 1`), middle reports `≤ m ≤ m²`. -/
theorem dag_T_eq {k m R : ℕ} [NeZero k] (hm : 1 ≤ m) (hR : 1 ≤ R) (H : Cfg k m)
    (hH : ∀ i, (H i).card < m) : dagWorth (dagProf (R := R) H) univ = Tv H := by
  have hcap : ∀ e, 0 ≤ dagProf (R := R) H e := by
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [dagProf] <;>
      first | positivity | (split_ifs <;> positivity)
  have hsum : ∀ i, ∑ j, dagProf (R := R) H (i, .uv j) = (m : ℝ) + ((m : ℝ) - 1) * ((H i).card : ℝ) := by
    intro i
    have hj : ∀ j, dagProf (R := R) H (i, .uv j) = 1 + ((m : ℝ) - 1) * (if j ∈ H i then 1 else 0) := by
      intro j
      simp only [dagProf]
      split_ifs <;> ring
    rw [sum_congr rfl (fun j _ => hj j), sum_add_distrib, ← mul_sum, sum_boole]
    simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmin_le : ∀ i, (minType H : ℝ) ≤ ((H i).card : ℝ) := fun i =>
    by exact_mod_cast (Finset.inf'_le (fun j => (H j).card) (Finset.mem_univ i) : minType H ≤ (H i).card)
  have hmin_nn : (0 : ℝ) ≤ minType H := Nat.cast_nonneg _
  have hmin_lt : (minType H : ℝ) + 1 ≤ m := by
    have h0 : ((H 0).card : ℝ) + 1 ≤ m := by exact_mod_cast hH 0
    linarith [hmin_le 0]
  refine le_antisymm (dag_T_le hm H) ?_
  refine dag_coalition (NeZero.pos k) _ hcap (fun _ => ⟨0, hR⟩) (fun _ => ⟨0, hR⟩)
    (fun _ => univ) univ (fun i => by simp) (Tv H) ?_ ?_ ?_
  · unfold Tv
    nlinarith
  · intro i
    rw [hsum i]
    have h1 := hmin_le i
    unfold Tv
    nlinarith
  · intro i
    refine ⟨?_, ?_, fun j _ => ⟨?_, ?_⟩⟩
    · simp only [dagProf]
      unfold Tv
      nlinarith
    · simp only [dagProf]
      unfold Tv
      nlinarith
    · simp only [dagProf]
      split_ifs <;> nlinarith
    · simp only [dagProf]
      split_ifs <;> nlinarith

end Withholding.Skel
