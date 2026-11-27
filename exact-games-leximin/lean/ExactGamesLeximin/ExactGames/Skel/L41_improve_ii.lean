import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L40_improve_i
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L41: `improve_ii`

Group: sec7. Uses: `improve_i` (L40_improve_i), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 7.3 (ii)** (l. 1077–1082, 1092–1093): for every nonempty `A ⊆ L` some proper `φ`-tight `T` has `|T ∩ A| < [f ∈ T]|P ∩ A| + [g ∈ T]|Q ∩ A|` (`eq:istar`).

**Proof hint.** By contradiction (`push_neg`): every proper tight `T` has `⟨ν^T, 1_A⟩ ≥ 0`, where `d = fun i => if i ∈ A then 1 else 0` and `nuPair P Q f g T d = |T ∩ A| - [f ∈ T]|P ∩ A| - [g ∈ T]|Q ∩ A|` (as `A ⊆ P ∪ Q`; `Finset.sum_boole`, `Finset.inter_assoc`; cast the `ℕ` inequality). So `d ∈ 𝒟_L`, `d ≥ 0`, and `improve_i` gives `d = 0` on `L`, false at any `a ∈ A`. -/
theorem improve_ii {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {A : Finset (Fin n)} (hA : A ⊆ L)
    (hAne : A.Nonempty) : ∃ T, T ≠ univ ∧ Tight v φ T ∧
      (T ∩ A).card < (if f ∈ T then (P ∩ A).card else 0) + (if g ∈ T then (Q ∩ A).card else 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨d, hd_def⟩ : ∃ d : Fin n → ℝ, d = fun i => if i ∈ A then 1 else 0 := ⟨_, rfl⟩
  have hdfun : ∀ i, d i = if i ∈ A then 1 else 0 := fun i => by rw [hd_def]
  have hAPQ : A ⊆ P ∪ Q := by rw [hs.union]; exact hA
  have hdS : ∀ S : Finset (Fin n), ∑ i ∈ S, d i = ((S ∩ A).card : ℝ) := by
    intro S
    simp only [hdfun]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hnn : ∀ i ∈ L, 0 ≤ d i := fun i _ => by
    rw [hdfun]; split_ifs <;> norm_num
  have hdL : InDL v φ P Q f g d := by
    intro T hTu hT
    have hc := hcon T hTu hT
    have hc' := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_ite] at hc'
    unfold nuPair
    have hTA : T ∩ (P ∪ Q) ∩ A = T ∩ A := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hAPQ]
    rw [hdS, hTA, hdS, hdS]
    split_ifs at hc' ⊢ <;> linarith
  have hImp := improve_i hs hdL hnn
  obtain ⟨a, ha⟩ := hAne
  have h0 := hImp a (hA ha)
  rw [hdfun, if_pos ha] at h0
  norm_num at h0

end ExactGames.Skel
