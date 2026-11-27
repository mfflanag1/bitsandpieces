import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L73_dag_coalition

/-!
# Lemma L75: `dag_fan_avg`

Group: dag. Difficulty guess: hard. Uses: `dag_coalition` (L73_dag_coalition).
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

private theorem me_sum {m R : ℕ} (g : ME m R → ℝ) :
    ∑ x, g x = ∑ s, g (.sl s) + ∑ s, ∑ j, g (.lu s j) + ∑ j, g (.uv j)
      + ∑ j, ∑ t, g (.vr j t) + ∑ t, g (.rs t) := by
  rw [← Equiv.sum_comp (meEquiv m R).symm g]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [meEquiv, Equiv.coe_fn_symm_mk, add_assoc]

private theorem count_fun {k R : ℕ} (i : Fin k) (g : Fin R → ℝ) :
    ∑ σ : Fin k → Fin R, g (σ i) = (R : ℝ) ^ (k - 1) * ∑ s, g s := by
  have hcard : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  calc ∑ σ : Fin k → Fin R, g (σ i)
      = ∑ p : Fin R × ({j : Fin k // j ≠ i} → Fin R), g p.1 :=
        (Equiv.sum_comp (Equiv.piSplitAt i (fun _ : Fin k => Fin R)).symm
          (fun σ => g (σ i))).symm.trans (by simp)
    _ = ∑ a : Fin R, ∑ f : {j : Fin k // j ≠ i} → Fin R, g a := by
        rw [Fintype.sum_prod_type]
    _ = (R : ℝ) ^ (k - 1) * ∑ s, g s := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard,
          nsmul_eq_mul, Finset.mul_sum]
        push_cast
        apply Finset.sum_congr rfl
        intro a _
        ring

private theorem ite_pred_single {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (a : α) (ha : ∀ x, P x → x = a) (hpa : P a) :
    ∑ x, (if P x then f x else 0) = f a := by
  rw [Finset.sum_eq_single a (fun x _ hx => if_neg (fun h => hx (ha x h)))
    (fun h => absurd (Finset.mem_univ a) h), if_pos hpa]

private theorem ite_pred_mem {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (T : Finset α) (hP : ∀ x, P x ↔ x ∈ T) :
    ∑ x, (if P x then f x else 0) = ∑ x ∈ T, f x := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp [hP]

/-- Coalition of the fan construction: left fan `σ i`, branches `J i`, right fan `τ i`. -/
private def coalPred {k m R : ℕ} (J : Fin k → Finset (Fin m)) (σ τ : Fin k → Fin R) :
    DE k m R → Prop
  | (i, .sl s) => s = σ i
  | (i, .lu s j) => s = σ i ∧ j ∈ J i
  | (i, .uv j) => j ∈ J i
  | (i, .vr j t) => t = τ i ∧ j ∈ J i
  | (i, .rs t) => t = τ i

/-- Per-module pieces: left-fan auxiliary payments, middle payments, right-fan payments. -/
private noncomputable def Af {k m R : ℕ} (Y : DE k m R → ℝ) (J : Fin k → Finset (Fin m))
    (i : Fin k) (s : Fin R) : ℝ :=
  Y (i, .sl s) + ∑ j ∈ J i, Y (i, .lu s j)

private noncomputable def Bf {k m R : ℕ} (Y : DE k m R → ℝ) (J : Fin k → Finset (Fin m))
    (i : Fin k) (t : Fin R) : ℝ :=
  ∑ j ∈ J i, Y (i, .vr j t) + Y (i, .rs t)

private noncomputable def Mf {k m R : ℕ} (Y : DE k m R → ℝ) (J : Fin k → Finset (Fin m))
    (i : Fin k) : ℝ :=
  ∑ j ∈ J i, Y (i, .uv j)

/-- Averaging coverage over uniformly random fans (paper l. 2063–2064, 2088–2096): any particular auxiliary edge is in the coalition with probability `≤ 1/R`.

**Proof hint.** For every fan choice `(σ, τ) : (Fin k → Fin R) × (Fin k → Fin R)` let `S(σ,τ)` be the coalition of `dag_coalition` with branches `J`; coverage (`hy.cover`) and `dag_coalition` (with `b = dagProf H`, `V ≤ m²` bounds the fan edges, middle reports `≤ m ≤ m²`) give `V ≤ Σ_{mid in J} y + Σ_{aux e ∈ S(σ,τ)} y_e`. Sum over all `R^{2k}` choices (`Fintype.card_fun`) and divide: each auxiliary edge of module `i` lies in `S(σ,τ)` for at most `R^{2k}/R` choices (it requires `σ i` or `τ i` to take one value; `Finset.card_filter` of `Fintype.piFinset`), so the averaged auxiliary payment is `≤ auxPay/R` (`y ≥ 0`). -/
theorem dag_fan_avg {k m R : ℕ} (hk : 0 < k) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (y : (DE k m R → ℝ) → DE k m R → ℝ) (hy : AdmissibleS dagWorth y) (H : Cfg k m)
    (J : Fin k → Finset (Fin m)) (V : ℝ) (hV0 : 0 ≤ V) (hVm : V ≤ (m : ℝ) ^ 2)
    (hV : ∀ i, V ≤ ∑ j ∈ J i, dagProf (R := R) H (i, .uv j)) :
    V ≤ ∑ i, ∑ j ∈ J i, midPay y H i j + auxPay y H / R := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbnn : ∀ e, 0 ≤ dagProf (R := R) H e := by
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [dagProf] <;>
      first | positivity | (split_ifs <;> positivity)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hYnn0 : ∀ e, 0 ≤ y (dagProf (R := R) H) e := fun e => hy.nonneg _ hbnn e
  set Y := y (dagProf (R := R) H) with hY
  have hYnn : ∀ e, 0 ≤ Y e := hYnn0
  -- pointwise bound for each pair of fans
  have hpt : ∀ σ τ : Fin (k' + 1) → Fin R,
      V ≤ ∑ i, (Af Y J i (σ i) + Mf Y J i + Bf Y J i (τ i)) := by
    intro σ τ
    have hS : ∀ i, (i, ME.sl (σ i)) ∈ univ.filter (coalPred J σ τ) ∧
        (i, ME.rs (τ i)) ∈ univ.filter (coalPred J σ τ) ∧
        ∀ j ∈ J i, (i, ME.lu (σ i) j) ∈ univ.filter (coalPred J σ τ) ∧
          (i, ME.uv j) ∈ univ.filter (coalPred J σ τ) ∧
          (i, ME.vr j (τ i)) ∈ univ.filter (coalPred J σ τ) := by
      intro i
      refine ⟨by simp [coalPred], by simp [coalPred], fun j hj => ⟨?_, ?_, ?_⟩⟩ <;>
        simp [coalPred, hj]
    have haux : ∀ i, V ≤ dagProf (R := R) H (i, .sl (σ i)) ∧
        V ≤ dagProf (R := R) H (i, .rs (τ i)) ∧
        ∀ j ∈ J i, dagProf (R := R) H (i, .uv j) ≤ dagProf (R := R) H (i, .lu (σ i) j) ∧
          dagProf (R := R) H (i, .uv j) ≤ dagProf (R := R) H (i, .vr j (τ i)) := by
      intro i
      refine ⟨?_, ?_, fun j _ => ⟨?_, ?_⟩⟩ <;> simp only [dagProf] <;>
        (try split_ifs) <;> nlinarith
    have h1 := dag_coalition (Nat.succ_pos k') (dagProf (R := R) H) hbnn σ τ J
      (univ.filter (coalPred J σ τ)) hS V hV0 hV haux
    have h2 := hy.cover (dagProf (R := R) H) hbnn (univ.filter (coalPred J σ τ))
    rw [← hY] at h2
    have h3 : ∑ e ∈ univ.filter (coalPred J σ τ), Y e =
        ∑ i, (Af Y J i (σ i) + Mf Y J i + Bf Y J i (τ i)) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [me_sum]
      unfold Af Bf Mf
      try dsimp only
      have e1 : ∑ x, (if coalPred J σ τ (i, .sl x) then Y (i, .sl x) else 0) = Y (i, .sl (σ i)) :=
        ite_pred_single _ _ (σ i) (fun x hx => hx) rfl
      have e2 : ∑ s, ∑ j, (if coalPred J σ τ (i, .lu s j) then Y (i, .lu s j) else 0) =
          ∑ j ∈ J i, Y (i, .lu (σ i) j) := by
        rw [Finset.sum_eq_single (σ i)]
        · exact ite_pred_mem _ _ _ (fun j => ⟨fun h => (h : σ i = σ i ∧ j ∈ J i).2,
            fun hj => ⟨rfl, hj⟩⟩)
        · intro s _ hs
          exact Finset.sum_eq_zero (fun j _ => if_neg (fun h => hs (h : s = σ i ∧ j ∈ J i).1))
        · intro h; exact absurd (Finset.mem_univ _) h
      have e3 : ∑ j, (if coalPred J σ τ (i, .uv j) then Y (i, .uv j) else 0) =
          ∑ j ∈ J i, Y (i, .uv j) :=
        ite_pred_mem _ _ _ (fun _ => Iff.rfl)
      have e4 : ∑ j, ∑ t, (if coalPred J σ τ (i, .vr j t) then Y (i, .vr j t) else 0) =
          ∑ j ∈ J i, Y (i, .vr j (τ i)) := by
        have hin : ∀ j, ∑ t, (if coalPred J σ τ (i, .vr j t) then Y (i, .vr j t) else 0) =
            if j ∈ J i then Y (i, .vr j (τ i)) else 0 := by
          intro j
          rw [Finset.sum_eq_single (τ i)]
          · by_cases hj : j ∈ J i
            · rw [if_pos hj]
              exact if_pos (show coalPred J σ τ (i, .vr j (τ i)) from ⟨rfl, hj⟩)
            · rw [if_neg hj]
              exact if_neg (fun h => hj (h : τ i = τ i ∧ j ∈ J i).2)
          · intro t _ ht
            exact if_neg (fun h => ht (h : t = τ i ∧ j ∈ J i).1)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl (fun j _ => hin j)]
        exact ite_pred_mem (fun j => j ∈ J i) (fun j => Y (i, .vr j (τ i))) (J i) (fun _ => Iff.rfl)
      have e5 : ∑ t, (if coalPred J σ τ (i, .rs t) then Y (i, .rs t) else 0) =
          Y (i, .rs (τ i)) :=
        ite_pred_single _ _ (τ i) (fun x hx => hx) rfl
      rw [e1, e2, e3, e4, e5]
      ring
    linarith
  -- averaging over the fans
  have hcA : ∑ σ : Fin (k' + 1) → Fin R, ∑ i, Af Y J i (σ i) =
      (R : ℝ) ^ k' * ∑ i, ∑ s, Af Y J i s := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := count_fun (k := k' + 1) i (fun s => Af Y J i s)
    simpa using this
  have hcB : ∑ τ : Fin (k' + 1) → Fin R, ∑ i, Bf Y J i (τ i) =
      (R : ℝ) ^ k' * ∑ i, ∑ t, Bf Y J i t := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := count_fun (k := k' + 1) i (fun t => Bf Y J i t)
    simpa using this
  have htot := Finset.sum_le_sum (fun σ (_ : σ ∈ (univ : Finset (Fin (k' + 1) → Fin R))) =>
    Finset.sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (Fin (k' + 1) → Fin R))) => hpt σ τ))
  have hexp : ∑ σ : Fin (k' + 1) → Fin R, ∑ τ : Fin (k' + 1) → Fin R,
      ∑ i, (Af Y J i (σ i) + Mf Y J i + Bf Y J i (τ i)) =
      (R : ℝ) ^ (k' + 1) * (∑ σ : Fin (k' + 1) → Fin R, ∑ i, Af Y J i (σ i)) +
        (R : ℝ) ^ (k' + 1) * ((R : ℝ) ^ (k' + 1) * ∑ i, Mf Y J i) +
        (R : ℝ) ^ (k' + 1) * (∑ τ : Fin (k' + 1) → Fin R, ∑ i, Bf Y J i (τ i)) := by
    have step : ∀ σ τ : Fin (k' + 1) → Fin R,
        ∑ i, (Af Y J i (σ i) + Mf Y J i + Bf Y J i (τ i)) =
          (∑ i, Af Y J i (σ i)) + (∑ i, Mf Y J i) + ∑ i, Bf Y J i (τ i) := by
      intro σ τ
      simp only [Finset.sum_add_distrib]
    simp only [step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [← Finset.mul_sum]
  have hLHS : ∑ σ : Fin (k' + 1) → Fin R, ∑ τ : Fin (k' + 1) → Fin R, V =
      (R : ℝ) ^ (k' + 1) * ((R : ℝ) ^ (k' + 1) * V) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [hLHS, hexp, hcA, hcB] at htot
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hP : (0 : ℝ) < (R : ℝ) ^ k' := pow_pos hRpos k'
  have hN : (R : ℝ) ^ (k' + 1) = R * (R : ℝ) ^ k' := by ring
  rw [hN] at htot
  have hAux : auxPay y H = ∑ i, (∑ s, Y (i, .sl s) + ∑ s, ∑ j, Y (i, .lu s j) +
      ∑ j, ∑ t, Y (i, .vr j t) + ∑ t, Y (i, .rs t)) := by
    unfold auxPay
    rw [← hY, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have f1 : ∑ s, (if ¬ isMid (i, (ME.sl s : ME m R)) then Y (i, .sl s) else 0) = ∑ s, Y (i, .sl s) :=
      Finset.sum_congr rfl (fun s _ => if_pos (fun h => h))
    have f2 : ∑ s, ∑ j, (if ¬ isMid (i, (ME.lu s j : ME m R)) then Y (i, .lu s j) else 0) =
        ∑ s, ∑ j, Y (i, .lu s j) :=
      Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun j _ => if_pos (fun h => h)))
    have f3 : ∑ j, (if ¬ isMid (i, (ME.uv j : ME m R)) then Y (i, .uv j) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => if_neg (fun h => h trivial))
    have f4 : ∑ j, ∑ t, (if ¬ isMid (i, (ME.vr j t : ME m R)) then Y (i, .vr j t) else 0) =
        ∑ j, ∑ t, Y (i, .vr j t) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => if_pos (fun h => h)))
    have f5 : ∑ t, (if ¬ isMid (i, (ME.rs t : ME m R)) then Y (i, .rs t) else 0) = ∑ t, Y (i, .rs t) :=
      Finset.sum_congr rfl (fun t _ => if_pos (fun h => h))
    rw [me_sum]
    try dsimp only
    rw [f1, f2, f3, f4, f5]
    ring
  have hterm : ∀ i, (∑ s, Af Y J i s + ∑ t, Bf Y J i t) ≤
      ∑ s, Y (i, .sl s) + ∑ s, ∑ j, Y (i, .lu s j) + ∑ j, ∑ t, Y (i, .vr j t) +
        ∑ t, Y (i, .rs t) := by
    intro i
    unfold Af Bf
    simp only [Finset.sum_add_distrib]
    have hl : ∑ s, ∑ j ∈ J i, Y (i, .lu s j) ≤ ∑ s, ∑ j, Y (i, .lu s j) :=
      Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hYnn _)
    have hv : ∑ t, ∑ j ∈ J i, Y (i, .vr j t) ≤ ∑ j, ∑ t, Y (i, .vr j t) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => Finset.sum_nonneg (fun t _ => hYnn _))
    linarith
  have hXle : (∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t ≤ auxPay y H := by
    have e : (∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t =
        ∑ i, (∑ s, Af Y J i s + ∑ t, Bf Y J i t) := by
      rw [← Finset.sum_add_distrib]
    rw [e, hAux]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hfin : V ≤ (∑ i, Mf Y J i) + ((∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t) / R := by
    have h2 : ((R : ℝ) * (R : ℝ) ^ k' * (R : ℝ) ^ k') * ((R : ℝ) * V) ≤
        ((R : ℝ) * (R : ℝ) ^ k' * (R : ℝ) ^ k') *
          ((R : ℝ) * (∑ i, Mf Y J i) + ((∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t)) := by
      linarith [htot]
    have key := le_of_mul_le_mul_left h2 (mul_pos (mul_pos hRpos hP) hP)
    rw [← sub_nonneg]
    have e : (∑ i, Mf Y J i) + ((∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t) / R - V =
        ((R : ℝ) * (∑ i, Mf Y J i) + ((∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t) -
          (R : ℝ) * V) / R := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) hRpos.le
  have hMid : ∑ i, ∑ j ∈ J i, midPay y H i j = ∑ i, Mf Y J i := rfl
  have hdiv : ((∑ i, ∑ s, Af Y J i s) + ∑ i, ∑ t, Bf Y J i t) / R ≤ auxPay y H / R := by
    gcongr
  rw [hMid]
  linarith [hfin, hdiv]