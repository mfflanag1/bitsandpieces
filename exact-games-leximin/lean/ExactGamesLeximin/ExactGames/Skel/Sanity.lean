import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Examples

/-!
# Sanity checks

1. The general families of `Defs.lean`, at the corner parameters, are **the same games** as the
   kernel-certified examples of `Examples.lean` (which were generated from the paper's numbers),
   and their proposed leximin allocations agree:
   `F1.game 4 = fam1m4`, `F2.game 2 4 = fam2m2h4`, `F3.game 3 2 = ex27` (Example 2.7),
   `F3.game 3 3 = fam3m3h3`, `FA.game 2 2 = famA22`, `FB.game 3 = famB3`.
2. The standing hypotheses `SplitHyp` of Section 7 are satisfiable (by `famA22` and `famB3`).
3. The values of `mmin`.
-/

namespace ExactGames.Skel.Sanity

open Finset ExactGames ExactGames.Skel

/-- Two lower envelopes with the same set of generators agree. -/
theorem envOf_congr {n : ℕ} {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (G : ι → Fin n → ℝ) (G' : κ → Fin n → ℝ) (h1 : ∀ j, ∃ j', G j = G' j')
    (h2 : ∀ j', ∃ j, G' j' = G j) : envOf G = envOf G' := by
  funext S
  apply le_antisymm
  · apply Finset.le_inf'
    intro j' _
    obtain ⟨j, hj⟩ := h2 j'
    rw [hj]
    exact Finset.inf'_le _ (mem_univ j)
  · apply Finset.le_inf'
    intro j _
    obtain ⟨j', hj⟩ := h1 j
    rw [hj]
    exact Finset.inf'_le _ (mem_univ j')

theorem fam1m4_env : fam1m4 = envOf (fun j (i : Fin 5) => (fam1m4G j i : ℝ)) :=
  (envelope_cast (by norm_num) fam1m4G).symm
theorem fam2m2h4_env : fam2m2h4 = envOf (fun j (i : Fin 6) => (fam2m2h4G j i : ℝ)) :=
  (envelope_cast (by norm_num) fam2m2h4G).symm
theorem ex27_env : ex27 = envOf (fun j (i : Fin 5) => (ex27G j i : ℝ)) :=
  (envelope_cast (by norm_num) ex27G).symm
theorem fam3m3h3_env : fam3m3h3 = envOf (fun j (i : Fin 6) => (fam3m3h3G j i : ℝ)) :=
  (envelope_cast (by norm_num) fam3m3h3G).symm
theorem famA22_env : famA22 = envOf (fun j (i : Fin 6) => (famA22G j i : ℝ)) :=
  (envelope_cast (by norm_num) famA22G).symm
theorem famB3_env : famB3 = envOf (fun j (i : Fin 6) => (famB3G j i : ℝ)) :=
  (envelope_cast (by norm_num) famB3G).symm

/-! ### Proposition 6.1 at `m = 4` -/

theorem F1_gen_4 : ∀ j, F1.G 4 j = fun i => (fam1m4G j i : ℝ) := by
  intro j; funext i
  fin_cases j <;> fin_cases i <;> norm_num [F1.G, F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, fam1m4G]

theorem F1_game_4 : F1.game 4 = fam1m4 := by
  rw [fam1m4_env]
  exact envOf_congr _ _ (fun j => ⟨j, F1_gen_4 j⟩) (fun j => ⟨j, (F1_gen_4 j).symm⟩)

theorem F1_psi_4 : F1.psi 4 = fam1m4ψ := by
  funext i; fin_cases i <;> norm_num [F1.psi, F1.phi, fam1m4ψ, fam1m4ψq]

/-! ### Proposition 6.2 at `(m, h) = (2, 4)` (`D = 2`) -/

/-- The row of `fam2m2h4G` equal to each general generator. -/
def F2idx : Fin 3 ⊕ Fin 6 → Fin 5
  | .inl a => ![0, 1, 4] a
  | .inr j => ![4, 4, 4, 4, 2, 3] j

theorem F2_gen_24 : ∀ j, F2.G 2 4 j = fun i => (fam2m2h4G (F2idx j) i : ℝ) := by
  rintro (a | j) <;> funext i
  · fin_cases a <;> fin_cases i <;>
      norm_num [F2.G, F2.gen, F2.u, F2.z, F2.phi, F2.D, F2.rho, F2.Q, F2.K, F2.P, F2.H,
        F2idx, fam2m2h4G] <;> norm_cast
  · fin_cases j <;> fin_cases i <;>
      norm_num [F2.G, F2.gen, F2.w, F2.q, F2.phi, F2.D, F2.rho, F2.Q, F2.K, F2.P, F2.H,
        F2idx, fam2m2h4G] <;> norm_cast

theorem F2_game_24 : F2.game 2 4 = fam2m2h4 := by
  rw [fam2m2h4_env]
  refine envOf_congr _ _ (fun j => ⟨F2idx j, F2_gen_24 j⟩) (fun j' => ?_)
  fin_cases j'
  · exact ⟨.inl 0, (F2_gen_24 (.inl 0)).symm⟩
  · exact ⟨.inl 1, (F2_gen_24 (.inl 1)).symm⟩
  · exact ⟨.inr 4, (F2_gen_24 (.inr 4)).symm⟩
  · exact ⟨.inr 5, (F2_gen_24 (.inr 5)).symm⟩
  · exact ⟨.inl 2, (F2_gen_24 (.inl 2)).symm⟩

theorem F2_psi_24 : F2.psi 2 4 = fam2m2h4ψ := by
  funext i; fin_cases i <;>
    norm_num [F2.psi, F2.phi, F2.D, F2.rho, F2.P, F2.H, fam2m2h4ψ, fam2m2h4ψq]

/-! ### Proposition 6.3 at `(m, h) = (3, 2)` (Example 2.7) and `(3, 3)` -/

def F3idx : Fin 4 ⊕ Fin (3 + 2) → Fin 4
  | .inl a => a
  | .inr _ => 3

theorem F3_gen_32 : ∀ j, F3.G 3 2 j = fun i => (ex27G (F3idx j) i : ℝ) := by
  rintro (a | j) <;> funext i
  · fin_cases a <;> fin_cases i <;>
      norm_num [F3.G, F3.gen, F3.a, F3.b, F3.c, F3.phi, F3.Q, F3.H, F3idx, ex27G]
  · fin_cases j <;> fin_cases i <;>
      norm_num [F3.G, F3.gen, F3.phi, F3.Q, F3.H, F3idx, ex27G] <;> norm_cast

theorem F3_game_32 : F3.game 3 2 = ex27 := by
  rw [ex27_env]
  exact envOf_congr _ _ (fun j => ⟨F3idx j, F3_gen_32 j⟩)
    (fun j' => ⟨.inl j', (F3_gen_32 (.inl j')).symm⟩)

theorem F3_psi_32 : F3.psi 3 2 = ex27ψ := by
  funext i; fin_cases i <;> norm_num [F3.psi, F3.phi, F3.Q, F3.H, ex27ψ, ex27ψq]

def F3idx' : Fin 4 ⊕ Fin (3 + 3) → Fin 4
  | .inl a => a
  | .inr _ => 3

theorem F3_gen_33 : ∀ j, F3.G 3 3 j = fun i => (fam3m3h3G (F3idx' j) i : ℝ) := by
  rintro (a | j) <;> funext i
  · fin_cases a <;> fin_cases i <;>
      norm_num [F3.G, F3.gen, F3.a, F3.b, F3.c, F3.phi, F3.Q, F3.H, F3idx', fam3m3h3G]
  · fin_cases j <;> fin_cases i <;>
      norm_num [F3.G, F3.gen, F3.phi, F3.Q, F3.H, F3idx', fam3m3h3G] <;> norm_cast

theorem F3_game_33 : F3.game 3 3 = fam3m3h3 := by
  rw [fam3m3h3_env]
  exact envOf_congr _ _ (fun j => ⟨F3idx' j, F3_gen_33 j⟩)
    (fun j' => ⟨.inl j', (F3_gen_33 (.inl j')).symm⟩)

theorem F3_psi_33 : F3.psi 3 3 = fam3m3h3ψ := by
  funext i; fin_cases i <;> norm_num [F3.psi, F3.phi, F3.Q, F3.H, fam3m3h3ψ, fam3m3h3ψq]

/-! ### Proposition 7.5 at `p = q = 2` -/

def FAidx : Fin 3 ⊕ Fin (2 + 2 + 2) → Fin 6
  | .inl a => ![0, 1, 2] a
  | .inr j => ![3, 4, 0, 5, 0, 0] j

theorem FA_gen_22 : ∀ j, FA.G 2 2 j = fun i => (famA22G (FAidx j) i : ℝ) := by
  rintro (a | j) <;> funext i
  · fin_cases a <;> fin_cases i <;>
      norm_num [FA.G, FA.gen, FA.A0, FA.A1, FA.A2, FA.pi, FA.sig, FA.sig', FAidx, famA22G] <;> norm_cast
  · fin_cases j <;> fin_cases i <;>
      norm_num [FA.G, FA.gen, FA.A0, FA.A3, FA.A4, FA.pi, FA.sig, FA.oth, FAidx, famA22G] <;> norm_cast

theorem FA_game_22 : FA.game 2 2 = famA22 := by
  rw [famA22_env]
  refine envOf_congr _ _ (fun j => ⟨FAidx j, FA_gen_22 j⟩) (fun j' => ?_)
  fin_cases j'
  · exact ⟨.inl 0, (FA_gen_22 (.inl 0)).symm⟩
  · exact ⟨.inl 1, (FA_gen_22 (.inl 1)).symm⟩
  · exact ⟨.inl 2, (FA_gen_22 (.inl 2)).symm⟩
  · exact ⟨.inr 0, (FA_gen_22 (.inr 0)).symm⟩
  · exact ⟨.inr 1, (FA_gen_22 (.inr 1)).symm⟩
  · exact ⟨.inr 3, (FA_gen_22 (.inr 3)).symm⟩

theorem FA_psi_22 : FA.psi 2 2 = famA22ψ := by
  funext i; fin_cases i <;> norm_num [FA.psi, FA.A0, famA22ψ, famA22ψq]

/-! ### Proposition 7.6 at `q = 3` -/

theorem FB_gen_3 : ∀ j, FB.G 3 j = fun i => (famB3G j i : ℝ) := by
  intro j; funext i
  fin_cases j <;> fin_cases i <;> norm_num [FB.G, FB.gen, FB.B0, FB.B1, FB.B2, FB.B3, famB3G]

theorem FB_game_3 : FB.game 3 = famB3 := by
  rw [famB3_env]
  exact envOf_congr _ _ (fun j => ⟨j, FB_gen_3 j⟩) (fun j => ⟨j, (FB_gen_3 j).symm⟩)

theorem FB_psi_3 : FB.psi 3 = famB3ψ := by
  funext i; fin_cases i <;> norm_num [FB.psi, FB.B0, famB3ψ, famB3ψq]

/-! ### The Section 7 hypotheses are satisfiable -/

theorem splitHyp_famA22 :
    SplitHyp famA22 famA22ψ {0, 1, 2, 3} {0, 1} {2, 3} 4 5 :=
  ⟨famA22_exact, famA22_zero, famA22_lmin, by decide, famA22_cut, famA22_slack, by decide,
    by decide, famA22_split.1, famA22_split.2.1⟩

theorem splitHyp_famB3 :
    SplitHyp famB3 famB3ψ {0, 1, 2, 3} {0} {1, 2, 3} 4 5 :=
  ⟨famB3_exact, famB3_zero, famB3_lmin, by decide, famB3_cut, famB3_slack, by decide,
    by decide, famB3_split.1, famB3_split.2.1⟩

/-! ### `m_min` -/

theorem mmin_values : mmin 1 = 4 ∧ mmin 2 = 3 ∧ mmin 3 = 3 ∧ mmin 4 = 2 ∧ mmin 9 = 2 := by
  decide

end ExactGames.Skel.Sanity
