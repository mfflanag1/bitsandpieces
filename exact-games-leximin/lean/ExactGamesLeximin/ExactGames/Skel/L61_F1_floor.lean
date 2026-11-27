import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L57_F1_total
import ExactGamesLeximin.ExactGames.Skel.L60_F1_pair_lb
import ExactGamesLeximin.ExactGames.Skel.L59_F1_core
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L61: `F1_floor`

Group: fam1. Uses: `F1_total` (L57_F1_total), `F1_pair_lb` (L60_F1_pair_lb), `F1_core` (L59_F1_core), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1, Leximin (l. 876–882): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`.

**Proof hint.** Bounds from `envOf_bounds` and `cf_facts` (`xs (F1.G m j) (cf (m+1) {2, m}) = F1.gen m j 2 + F1.gen m j m`): `x₂ + x_m ≥ m - 1`, `x₃ + x_m ≥ m - 1`; `xs x univ = 2m - 2` (core). Paper: `y = x - 1`, `y(N) = m - 3`, `y₃ + y_r ≥ m - 3` force `y = 0` off `{3, r}`; then `y_r = m - 3`, `y₃ = 0`. In Lean: `S = cf (m+1) (range (m+1) \ {2, m})` has `m - 1` players and `xs x S = xs x univ - (x₂ + x_m) ≤ m - 1`, so `sum_pin` gives `x = 1` on `S`; then `x_m ≥ m - 2` from the second bound, `x₂ + x_m = m - 1` and `x₂ ≥ 1` give `x_m = m - 2`, `x₂ = 1`. Conclude by `funext` and cases on `i.val`. -/
theorem F1_floor (m : ℕ) (hm : 4 ≤ m) :
    ∀ x ∈ Core (F1.game m), (∀ i, 1 ≤ x i) → x = F1.psi m := by
  intro x hx hx1
  have hT' : ∀ j, ∑ k ∈ range (m + 1), F1.gen m j k = 2 * (m : ℝ) - 2 := by
    intro j
    have h2 : 2 ≤ m := by omega
    have h3 : 3 ≤ m := by omega
    have hf3 : (range (m + 1)).filter (fun k => k < 3) = range 3 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hfm : (range (m + 1)).filter (fun k => k < m) = range m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    by_cases h4 : 4 < m
    · have h5 : 4 < m + 1 := by omega
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm, h2, h3, h4, h5] <;> ring
    · obtain rfl : m = 4 := by omega
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm] <;> norm_num
  have hpl : ∀ j, (m : ℝ) - 1 ≤ F1.gen m j 2 + F1.gen m j m ∧ (m : ℝ) - 1 ≤ F1.gen m j 3 + F1.gen m j m := by
    intro j
    have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;> split_ifs <;> first | linarith | (exfalso; omega)
  have hNle : xs x univ ≤ 2 * (m : ℝ) - 2 := by
    have e : xs (F1.G m 0) univ = ∑ k ∈ range (m + 1), F1.gen m 0 k :=
      Fin.sum_univ_eq_sum_range (fun k => F1.gen m 0 k) (m + 1)
    rw [hx.1, ← hT' 0, ← e]
    exact Finset.inf'_le (fun j => xs (F1.G m j) univ) (Finset.mem_univ 0)
  have hNle' : ∑ i, x i ≤ 2 * (m : ℝ) - 2 := hNle
  obtain ⟨a2, ha2⟩ : ∃ a : Fin (m + 1), a.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a : Fin (m + 1), a.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
  obtain ⟨am, ham⟩ : ∃ a : Fin (m + 1), a.val = m := ⟨⟨m, by omega⟩, rfl⟩
  have hne2 : a2 ≠ am := fun h => by have h' := congrArg Fin.val h; omega
  have hne3 : a3 ≠ am := fun h => by have h' := congrArg Fin.val h; omega
  have hne32 : a3 ≠ a2 := fun h => by have h' := congrArg Fin.val h; omega
  have hG2 : ∀ j, F1.G m j a2 = F1.gen m j 2 := fun j => by
    show F1.gen m j a2.val = F1.gen m j 2
    rw [ha2]
  have hG3 : ∀ j, F1.G m j a3 = F1.gen m j 3 := fun j => by
    show F1.gen m j a3.val = F1.gen m j 3
    rw [ha3]
  have hGm : ∀ j, F1.G m j am = F1.gen m j m := fun j => by
    show F1.gen m j am.val = F1.gen m j m
    rw [ham]
  set P2 : Finset (Fin (m + 1)) := ({a2, am} : Finset (Fin (m + 1))) with hP2
  set S : Finset (Fin (m + 1)) := P2ᶜ with hS
  have hv2 : (m : ℝ) - 1 ≤ envOf (F1.G m) P2 := by
    unfold envOf
    apply Finset.le_inf'
    intro j _
    show (m : ℝ) - 1 ≤ ∑ i ∈ P2, F1.G m j i
    rw [hP2, Finset.sum_pair hne2, hG2 j, hGm j]
    exact (hpl j).1
  have hv3 : (m : ℝ) - 1 ≤ envOf (F1.G m) ({a3, am} : Finset (Fin (m + 1))) := by
    unfold envOf
    apply Finset.le_inf'
    intro j _
    show (m : ℝ) - 1 ≤ ∑ i ∈ ({a3, am} : Finset (Fin (m + 1))), F1.G m j i
    rw [Finset.sum_pair hne3, hG3 j, hGm j]
    exact (hpl j).2
  have hcS : (S.card : ℝ) = (m : ℝ) - 1 := by
    rw [hS, Finset.card_compl, Fintype.card_fin, hP2, Finset.card_pair hne2,
      (by omega : m + 1 - 2 = m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsplit : ∑ i ∈ S, x i + ∑ i ∈ P2, x i = ∑ i, x i := by
    rw [hS]
    exact Finset.sum_compl_add_sum _ x
  have hone : ∑ i ∈ S, (1 : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcS
  have hge1 : ∑ i ∈ S, (1 : ℝ) ≤ ∑ i ∈ S, x i := Finset.sum_le_sum (fun i _ => hx1 i)
  have hS2ge : (m : ℝ) - 1 ≤ ∑ i ∈ P2, x i := le_trans hv2 (hx.2 P2)
  have hS2sum : ∑ i ∈ P2, x i = x a2 + x am := by
    rw [hP2]
    exact Finset.sum_pair hne2
  have hle : ∑ i ∈ S, x i ≤ ∑ i ∈ S, (1 : ℝ) := by
    rw [hone]
    linarith [hsplit, hNle', hS2ge]
  have hsp : ∀ i ∈ S, x i = 1 := by
    intro i hi
    have h := (Finset.sum_eq_sum_iff_of_le (f := fun _ => (1 : ℝ)) (g := x) (s := S)
      (fun i _ => hx1 i)).mp (le_antisymm hge1 hle)
    exact (h i hi).symm
  have hP2le : ∑ i ∈ P2, x i ≤ (m : ℝ) - 1 := by
    linarith [hsplit, hNle', hge1, hone]
  have ha3S : a3 ∈ S := by
    rw [hS, hP2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne32, hne3⟩
  have hx3 : x a3 = 1 := hsp a3 ha3S
  have h3' : (m : ℝ) - 1 ≤ x a3 + x am := by
    have h3'' : (m : ℝ) - 1 ≤ ∑ i ∈ ({a3, am} : Finset (Fin (m + 1))), x i :=
      le_trans hv3 (hx.2 _)
    rw [Finset.sum_pair hne3] at h3''
    exact h3''
  have hxam : x am = (m : ℝ) - 2 := by
    apply le_antisymm
    · linarith [hx1 a2, hS2sum, hS2ge, hP2le]
    · linarith [hx3, h3']
  have hxa2 : x a2 = 1 := by
    linarith [hx1 a2, hS2sum, hS2ge, hP2le, hxam]
  funext i
  have hilt := i.isLt
  by_cases hm2 : i.val = m
  · have hiam : i = am := Fin.ext (hm2.trans ham.symm)
    rw [hiam]
    show x am = (if am.val < m then (1 : ℝ) else 0) + (if am.val = m then (m : ℝ) - 2 else 0)
    rw [if_neg (show ¬ (am.val < m) by omega), if_pos (show am.val = m by omega), zero_add]
    exact hxam
  · have hlt : i.val < m := by omega
    show x i = (if i.val < m then (1 : ℝ) else 0) + (if i.val = m then (m : ℝ) - 2 else 0)
    rw [if_pos hlt, if_neg hm2, add_zero]
    by_cases hi2 : i = a2
    · rw [hi2]
      exact hxa2
    · have hmem : i ∈ S := by
        rw [hS, hP2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hi2, fun h => hm2 (by rw [h]; exact ham)⟩
      exact hsp i hmem

end ExactGames.Skel
