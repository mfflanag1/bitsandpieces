import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L24_superadd

/-!
# Lemma L25: `codim_one_mem_core`

Group: game. Difficulty guess: hard. Uses: `slack_facts` (L15_slack_facts), `superadd` (L24_superadd).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Codimension-one uniform lift (note.md Lemma 4(b), l. 88; archive Prop.
`lx-codimension-one-uniform-lift`): with `Sᶜ = {p}`, raising every member of `S` by `γ/|S|` and
lowering `p` by `γ` stays in the core.

**Proof hint.** Write `x = ψ + d`, `d = γ/|S|` on `S`, `-γ` at `p`; `univ = S ∪ {p}` disjointly
(`Finset.compl_eq_iff`/`hP`). Efficiency: `∑ d = |S| γ/|S| - γ = 0` (`Finset.sum_const`, `S.card
≠ 0`). Coalition `T`, `C = T ∩ S`: if `p ∉ T` then `T ⊆ S` and `d(T) ≥ 0 ≥ -slack T`. If `p ∈ T`
then `T = Sᶜ ∪ C`. `C = S`: `T = univ`, `d(T) = 0`. `C = ∅`: `T = {p}`; for `i ∈ S`, `superadd`
(disjoint `{p}`, `{i}`) gives `slack(Sᶜ ∪ {i}) ≤ slack(Sᶜ) + slack {i}`, so `slack(Sᶜ) ≥ γ`,
i.e. `-γ ≥ -slack T`. Otherwise `d(T) = |C|γ/|S| - γ ≥ -γ ≥ -(slack(Sᶜ∪C) - slack C) ≥ -slack(Sᶜ
∪ C)` (`hγ`, `slack_facts`). Convert `w T ≤ ∑_T x` ⇔ `-slack T ≤ ∑_T d`. -/
theorem codim_one_mem_core {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} {p : Fin n} (hP : Sᶜ = {p}) (hS2 : 2 ≤ S.card)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ C ⊆ S, C.Nonempty → C ≠ S → γ ≤ slack w ψ (Sᶜ ∪ C) - slack w ψ C) :
    (fun i => if i ∈ S then ψ i + γ / S.card else ψ i - γ) ∈ Core w := by
  have hSg : (S.card : ℝ) * (γ / S.card) = γ := by
    have hcS : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hpc : p ∈ Sᶜ := by
    rw [hP]
    exact Finset.mem_singleton_self p
  have hpS' : p ∉ S := Finset.mem_compl.mp hpc
  have hcompl_mem : ∀ i, i ∉ S → i = p := fun i hi => by
    have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    rw [hP] at hi'
    exact Finset.mem_singleton.mp hi'
  have hψ' : ∑ i, ψ i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, ψ i := hψ
  have hs : ∀ T, 0 ≤ slack w ψ T := (slack_facts hw hψ).2.1
  have hD : ∀ T : Finset (Fin n), -slack w ψ T ≤ ∑ i ∈ T, (if i ∈ S then γ / S.card else -γ) := by
    intro T
    by_cases hpT : p ∈ T
    · have hTS' : T \ (T ∩ S) = {p} := by
        ext i
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
        constructor
        · rintro ⟨hiT, hn⟩
          by_cases hiS : i ∈ S
          · exact absurd ⟨hiT, hiS⟩ hn
          · exact hcompl_mem i hiS
        · rintro rfl
          exact ⟨hpT, fun h => hpS' h.2⟩
      have hsd : ∑ i ∈ T \ (T ∩ S), (if i ∈ S then γ / S.card else -γ)
          + ∑ i ∈ T ∩ S, (if i ∈ S then γ / S.card else -γ)
          = ∑ i ∈ T, (if i ∈ S then γ / S.card else -γ) :=
        Finset.sum_sdiff Finset.inter_subset_left
      have e1 : ∑ i ∈ T ∩ S, (if i ∈ S then γ / S.card else -γ)
          = ((T ∩ S).card : ℝ) * (γ / S.card) := by
        rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_inter.mp hi).2),
          Finset.sum_const, nsmul_eq_mul]
      have e2 : ∑ i ∈ T \ (T ∩ S), (if i ∈ S then γ / S.card else -γ) = -γ := by
        rw [hTS', Finset.sum_singleton, if_neg hpS']
      have hDform : ∑ i ∈ T, (if i ∈ S then γ / S.card else -γ)
          = ((T ∩ S).card : ℝ) * (γ / S.card) - γ := by
        linarith
      rw [hDform]
      by_cases hC0 : T ∩ S = ∅
      · have hTeq : T = Sᶜ := by
          rw [hP]
          ext i
          constructor
          · intro hi
            by_cases hiS : i ∈ S
            · have hmem : i ∈ T ∩ S := Finset.mem_inter.mpr ⟨hi, hiS⟩
              rw [hC0] at hmem
              simp at hmem
            · exact Finset.mem_singleton.mpr (hcompl_mem i hiS)
          · intro hi
            rw [Finset.mem_singleton.mp hi]
            exact hpT
        obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
        have hne1 : ({i} : Finset (Fin n)) ≠ S := by
          intro h
          rw [← h, Finset.card_singleton] at hS2
          omega
        have hγi := hγ {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i) hne1
        have hdisj : Disjoint Sᶜ {i} :=
          Finset.disjoint_singleton_right.mpr (fun h => (Finset.mem_compl.mp h) hi)
        have hsup := superadd hw hdisj
        have hu : ∑ j ∈ Sᶜ ∪ {i}, ψ j = ∑ j ∈ Sᶜ, ψ j + ψ i := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hslackC : γ ≤ slack w ψ Sᶜ := by
          simp only [slack, Finset.sum_singleton] at hγi ⊢
          linarith [hu, hsup]
        rw [hC0, Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub, hTeq]
        linarith
      · by_cases hCS : T ∩ S = S
        · have hST : S ⊆ T := fun i hi => by
            have hmem : i ∈ T ∩ S := by
              rw [hCS]
              exact hi
            exact (Finset.mem_inter.mp hmem).1
          have hTu : T = univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            by_cases hiS : i ∈ S
            · exact hST hiS
            · rw [hcompl_mem i hiS]
              exact hpT
          rw [hCS, hSg, hTu]
          unfold slack
          linarith [hψ'.1]
        · have hCne : (T ∩ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hC0
          have hγC := hγ (T ∩ S) Finset.inter_subset_right hCne hCS
          have hTeq : T = Sᶜ ∪ (T ∩ S) := by
            ext i
            constructor
            · intro hi
              by_cases hiS : i ∈ S
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi, hiS⟩)
              · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hiS)
            · intro hi
              rcases Finset.mem_union.mp hi with h | h
              · have hip : i = p := by
                  rw [hP] at h
                  exact Finset.mem_singleton.mp h
                rw [hip]
                exact hpT
              · exact (Finset.mem_inter.mp h).1
          have hsT := congrArg (slack w ψ) hTeq
          have hsl : 0 ≤ slack w ψ (T ∩ S) := hs _
          have hcard : 0 ≤ ((T ∩ S).card : ℝ) * (γ / S.card) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg hγ0 (Nat.cast_nonneg _))
          linarith
    · have hTS : T ⊆ S := fun i hi => by
        by_contra hiS
        have hip := hcompl_mem i hiS
        rw [hip] at hi
        exact hpT hi
      have hnn : 0 ≤ ∑ i ∈ T, (if i ∈ S then γ / S.card else -γ) :=
        Finset.sum_nonneg (fun i hi => by
          rw [if_pos (hTS hi)]
          exact div_nonneg hγ0 (Nat.cast_nonneg _))
      linarith [hs T]
  refine ⟨?_, fun T => ?_⟩
  · dsimp only
    have hS' : ∑ i ∈ S, (if i ∈ S then ψ i + γ / S.card else ψ i - γ)
        = ∑ i ∈ S, ψ i + (S.card : ℝ) * (γ / S.card) := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos hi), Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
    have hC' : ∑ i ∈ Sᶜ, (if i ∈ S then ψ i + γ / S.card else ψ i - γ)
        = ∑ i ∈ Sᶜ, ψ i - γ := by
      rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_compl.mp hi)),
        Finset.sum_sub_distrib, Finset.sum_const, hP, Finset.card_singleton, one_smul]
    have hsx := Finset.sum_add_sum_compl S (fun i => if i ∈ S then ψ i + γ / S.card else ψ i - γ)
    have hsψ := Finset.sum_add_sum_compl S ψ
    linarith [hψ'.1, hsx, hsψ, hS', hC', hSg]
  · dsimp only
    have hxd : ∑ i ∈ T, (if i ∈ S then ψ i + γ / S.card else ψ i - γ)
        = ∑ i ∈ T, ψ i + ∑ i ∈ T, (if i ∈ S then γ / S.card else -γ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
    rw [hxd]
    have h1 := hD T
    unfold slack at h1
    linarith [hψ'.2 T]

end CarrierSkel
