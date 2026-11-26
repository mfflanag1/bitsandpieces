import ResultsWave1.P6.Skel.L01_aff_eval
import ResultsWave1.P6.Skel.L02_aff_eval_sum
import ResultsWave1.P6.Skel.L03_vt_aff
import ResultsWave1.P6.Skel.L04_chi_aff
import ResultsWave1.P6.Skel.L05_nonnegOn_sound
import ResultsWave1.P6.Skel.L06_posOn_sound
import ResultsWave1.P6.Skel.L07_eqOn_sound
import ResultsWave1.P6.Skel.L08_mx_of_mwValid
import ResultsWave1.P6.Skel.L09_mem_adm_of_inOK
import ResultsWave1.P6.Skel.L10_not_mem_adm_of_clsOK
import ResultsWave1.P6.Skel.L11_adm_eq
import ResultsWave1.P6.Skel.L12_step_eq
import ResultsWave1.P6.Skel.L13_round_eq
import ResultsWave1.P6.Skel.L14_piece_terminal
import ResultsWave1.P6.Skel.L15_itv_meets
import ResultsWave1.P6.Skel.L16_rayF_eval
import ResultsWave1.P6.Skel.L17_piece_claims
import ResultsWave1.P6.Skel.L18_piece_groups
import ResultsWave1.P6.Skel.L19_cover_sound
import ResultsWave1.P6.Skel.L20_vt_univ_zero
import ResultsWave1.P6.Skel.L21_ray_gap_algebra
import ResultsWave1.P6.Skel.L22_v_u_empty
import ResultsWave1.P6.Skel.L23_genQ_core
import ResultsWave1.P6.Skel.L24_genQ_mono_superadd
import ResultsWave1.P6.Skel.L25_translate_sets
import ResultsWave1.P6.Skel.L26_translate_iff
import ResultsWave1.P6.Skel.L27_shift_chi_mx
import ResultsWave1.P6.Skel.L28_shift_step
import ResultsWave1.P6.Skel.L29_shift_round
import ResultsWave1.P6.Skel.L30_shift_stable
import ResultsWave1.P6.Skel.L31_ss_relabel
import ResultsWave1.P6.Skel.RayData
import ResultsWave1.P6.Skel.Sanity

/-!
# P6 skeleton: main theorems, assembled from the lemma files (FROZEN)

No `sorry` here: every theorem is proved from the skeleton lemmas `L01`–`L31` (which may
still be `sorry` until the swarm fills them), the kernel-checked certificate data
`RayData*`/`RayCert*`, and the already certified files `ResultsWave1/P6/*.lean`.
See `Skel/STATEMENTS.md` for the map to the paper.

* (A) **Proposition 3** for every `t ≥ 0` (claims formula, gap, stability iff `t = 0`,
  round groups), replacing the seven spot checks `ray_*`.
* (B) **Corollary 1** and the five-player remark of Section 2.3, from explicitly cited
  hypotheses.
* (C) General Lemma 3, both directions of Lemma 2, the constant-shift invariance of
  Section 5, and the relabelling of `w`.
-/

namespace P6.Skel.Main

open Finset P6 P6.Skel

/-! ## (A) Proposition 3 for every `t ≥ 0` -/

/-- Every `t ≥ 0` lies in a checked piece of the certificate. -/
theorem piece_of {t : ℝ} (ht : 0 ≤ t) : ∃ p ∈ allPieces, pieceOK p = true ∧ p.I.Mem t := by
  obtain ⟨I, hI, hIt⟩ := cover_sound (lb := 0) allPieces_cover.1 (by simpa using ht)
  rw [← allPieces_cover.2, List.mem_map] at hI
  obtain ⟨p, hp, rfl⟩ := hI
  exact ⟨p, hp, List.all_eq_true.mp allPieces_ok p hp, hIt⟩

/-- **Proposition 3, claims formula** (l. 490–502), for every `t ≥ 0`: the procedure for
`v_t` terminates, and its egalitarian claims are the displayed vectors on the three closed
ranges. -/
theorem prop3_claims (t : ℝ) (ht : 0 ≤ t) :
    ∃ k, IsTerminal (vt t) k ∧
      (t ≤ 2/3 → ∀ i, claims (vt t) k i = rayF1 t i) ∧
      (2/3 ≤ t → t ≤ 1 → ∀ i, claims (vt t) k i = rayF2 t i) ∧
      (1 ≤ t → ∀ i, claims (vt t) k i = rayF3 t i) := by
  obtain ⟨p, -, hp, hpt⟩ := piece_of ht
  exact ⟨p.certs.length, piece_terminal hp hpt, piece_claims hp hpt⟩

/-- **Proposition 3, proof** (l. 520–521): `γ̂(t)(N) - v_t(N)` is `t`, `1 - t/2`, `1/2` on the
three ranges. -/
theorem prop3_gap (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (hk : IsTerminal (vt t) k) :
    (t ≤ 2/3 → ∑ i, claims (vt t) k i - vt t univ = t) ∧
    (2/3 ≤ t → t ≤ 1 → ∑ i, claims (vt t) k i - vt t univ = 1 - t / 2) ∧
    (1 ≤ t → ∑ i, claims (vt t) k i - vt t univ = 1 / 2) := by
  obtain ⟨k', hk', h1, h2, h3⟩ := prop3_claims t ht
  obtain rfl := hk.unique hk'
  have hv := vt_univ_zero.1 t
  obtain ⟨g1, g2, g3⟩ := ray_gap_algebra t
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [hv, Finset.sum_congr rfl (fun i _ => h1 h i)]; exact g1
  · rw [hv, Finset.sum_congr rfl (fun i _ => h2 h h' i)]; exact g2
  · rw [hv, Finset.sum_congr rfl (fun i _ => h3 h i)]; exact g3

/-- **Proposition 3, last sentence** (l. 503): for `t ≥ 0`, `v_t` is egalitarian stable iff
`t = 0`. -/
theorem prop3_stable_iff (t : ℝ) (ht : 0 ≤ t) : EgalitarianStable (vt t) ↔ t = 0 := by
  constructor
  · intro hs
    by_contra h0
    have tpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    obtain ⟨k, hk, -⟩ := prop3_claims t ht
    obtain ⟨g1, g2, g3⟩ := prop3_gap t ht hk
    refine not_stable_of_claims_sum_gt hk ?_ hs
    rcases le_or_gt t (2/3) with h | h
    · linarith [g1 h]
    · rcases le_or_gt t 1 with h' | h'
      · linarith [g2 h.le h']
      · linarith [g3 h'.le]
  · rintro rfl
    rw [vt_univ_zero.2]
    exact w_egalitarianStable

/-- **Proposition 3, proof** (l. 513–515): on `(0, 2/3)`, `(2/3, 1)` and `(1, ∞)` the groups of
players fixed in the three rounds are `56|13|24`, `56|1|234` and `15|36|24`. -/
theorem prop3_groups (t : ℝ) :
    (0 < t → t < 2/3 → IsTerminal (vt t) 3 ∧ (round (vt t) 1).P = {4, 5} ∧
      (round (vt t) 2).P = {0, 2, 4, 5}) ∧
    (2/3 < t → t < 1 → IsTerminal (vt t) 3 ∧ (round (vt t) 1).P = {4, 5} ∧
      (round (vt t) 2).P = {0, 4, 5}) ∧
    (1 < t → IsTerminal (vt t) 3 ∧ (round (vt t) 1).P = {0, 4} ∧
      (round (vt t) 2).P = {0, 2, 4, 5}) := by
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 => ?_⟩
  · obtain ⟨p, -, hp, hpt⟩ := piece_of (t := t) (by linarith)
    obtain ⟨hk, hP1, hP2⟩ := (piece_groups hp hpt).1 h0 h1
    have hT := piece_terminal hp hpt
    rw [hk] at hT
    exact ⟨hT, hP1, hP2⟩
  · obtain ⟨p, -, hp, hpt⟩ := piece_of (t := t) (by linarith)
    obtain ⟨hk, hP1, hP2⟩ := (piece_groups hp hpt).2.1 h0 h1
    have hT := piece_terminal hp hpt
    rw [hk] at hT
    exact ⟨hT, hP1, hP2⟩
  · obtain ⟨p, -, hp, hpt⟩ := piece_of (t := t) (by linarith)
    obtain ⟨hk, hP1, hP2⟩ := (piece_groups hp hpt).2.2 h0
    have hT := piece_terminal hp hpt
    rw [hk] at hT
    exact ⟨hT, hP1, hP2⟩

/-- **Proposition 3** (l. 487–504), complete: for every `t ≥ 0`, `v_t` is exact, monotone,
superadditive and has a stable core; its claims are the displayed vectors; and it is
egalitarian stable iff `t = 0`. -/
theorem proposition3 (t : ℝ) (ht : 0 ≤ t) :
    (IsExact (vt t) ∧ IsMonotone (vt t) ∧ IsSuperadditive (vt t) ∧ HasStableCore (vt t)) ∧
    (∃ k, IsTerminal (vt t) k ∧
      (t ≤ 2/3 → ∀ i, claims (vt t) k i = rayF1 t i) ∧
      (2/3 ≤ t → t ≤ 1 → ∀ i, claims (vt t) k i = rayF2 t i) ∧
      (1 ≤ t → ∀ i, claims (vt t) k i = rayF3 t i)) ∧
    (EgalitarianStable (vt t) ↔ t = 0) :=
  ⟨vt_properties ht, prop3_claims t ht, prop3_stable_iff t ht⟩

/-! ## (B) Corollary 1 and the five-player remark, from cited hypotheses -/

/-- Corollary 1, upper half (unconditional): six players suffice (Theorem 1's game `v`). -/
theorem corollary1_six : 6 ∈ StableNotEgalSizes :=
  ⟨by norm_num, v, v_u_empty.1, v_stableCore, v_not_egalitarianStable⟩

/-- **Corollary 1** (l. 441–452): six is the least number of players for which a game can have
a stable core without being egalitarian stable. Assumes the two cited theorems
(Estévez-Fernández 2012; Dietzenbacher 2021, Theorem 3.5) as hypotheses. -/
theorem corollary1 (hEF : CitedEstevezFernandez2012) (hD : CitedDietzenbacher2021) :
    IsLeast StableNotEgalSizes 6 := by
  refine ⟨corollary1_six, ?_⟩
  rintro n ⟨hn, g, hg0, hs, hne⟩
  by_contra hlt
  exact hne (hD.egalitarianStable_of_large n hn g hg0
    ((hEF.stable_iff_large n hn (by omega) g hg0).mp hs))

/-- Section 2.3, upper half (unconditional): the five-player exact game `u` of Mauri Masdeu
is not egalitarian stable. -/
theorem exact_half_five : 5 ∈ ExactNotEgalSizes :=
  ⟨by norm_num, u, v_u_empty.2, u_not_egalitarianStable.1, u_not_egalitarianStable.2⟩

/-- Section 2.3 (l. 196–199): five is the least number of players for which an exact game can
fail to be egalitarian stable. Assumes the cited theorems of Biswas et al. (1999) and
Dietzenbacher (2021, Theorem 3.5). -/
theorem exact_half_minimal (hB : CitedBiswas1999) (hD : CitedDietzenbacher2021) :
    IsLeast ExactNotEgalSizes 5 := by
  refine ⟨exact_half_five, ?_⟩
  rintro n ⟨hn, g, hg0, hx, hne⟩
  by_contra hlt
  exact hne (hD.egalitarianStable_of_large n hn g hg0
    (hB.large_of_exact n hn (by omega) g hg0 hx))

/-! ## (C) Other elementary statements of the note -/

/-- **Lemma 3** (l. 275–289), for an arbitrary nonempty finite set `Q` of generators with a
common sum `τ` (the certified `gen2_*` cover `|Q| = 2`). -/
theorem lemma3_general {n : ℕ} (Q : Finset (Fin n → ℝ)) (hQ : Q.Nonempty) {τ : ℝ}
    (hτ : ∀ q ∈ Q, xs q univ = τ) :
    genQ Q hQ ∅ = 0 ∧ genQ Q hQ univ = τ ∧ (∀ q ∈ Q, q ∈ Core (genQ Q hQ)) ∧
      IsExact (genQ Q hQ) ∧
      ((∀ q ∈ Q, 0 ≤ q) → IsMonotone (genQ Q hQ) ∧ IsSuperadditive (genQ Q hQ)) :=
  ⟨(genQ_core Q hQ hτ).1, (genQ_core Q hQ hτ).2.1, (genQ_core Q hQ hτ).2.2.1,
    (genQ_core Q hQ hτ).2.2.2, genQ_mono_superadd Q hQ⟩

/-- **Lemma 2** (l. 206–210), complete: `I(w+c) = I(w)+c`, `Core(w+c) = Core(w)+c`, and
exactness and stability of the core hold for `w + c` iff they hold for `w`. -/
theorem lemma2_full {n : ℕ} (w : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    Imputation (translate w c) = (fun x => x + c) '' Imputation w ∧
    Core (translate w c) = (fun x => x + c) '' Core w ∧
    (IsExact (translate w c) ↔ IsExact w) ∧
    (HasStableCore (translate w c) ↔ HasStableCore w) :=
  ⟨(translate_sets w c).2, (translate_sets w c).1, (translate_iff w c).1,
    (translate_iff w c).2⟩

/-- Section 5, opening (l. 456–461): for a constant `c = (α, …, α)`, `w + c` is egalitarian
stable iff `w` is; the terminal round is the same and every claim shifts by `α`. -/
theorem constant_shift {n : ℕ} (g : Finset (Fin n) → ℝ) (α : ℝ) :
    (EgalitarianStable (translate g (fun _ => α)) ↔ EgalitarianStable g) ∧
      ∀ k, IsTerminal g k → IsTerminal (translate g (fun _ => α)) k ∧
        ∀ i, claims (translate g (fun _ => α)) k i = claims g k i + α :=
  shift_stable g α

/-- l. 295–297: in the player order `(5,2,4,6,1,3)`, `U` and `V` read `(2,1,1,0,0,0)` and
`(0,0,0,2,1,1)`, and `w` is `min(ssA(S), ssB(S))` after this relabelling. -/
theorem w_relabel : Function.Bijective ssOrder ∧
    (∀ j, Uq (ssOrder j) = ssA j ∧ Vq (ssOrder j) = ssB j) ∧
    ∀ S : Finset (Fin 6), wq (S.image ssOrder) = min (∑ j ∈ S, ssA j) (∑ j ∈ S, ssB j) :=
  ss_relabel

end P6.Skel.Main
