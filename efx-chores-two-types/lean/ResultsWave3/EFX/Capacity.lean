import Mathlib
import ResultsWave3.EFX.Frame

/-!
# Lemma 6 (Capacity) as an explicit allocation of table bundles

The supplement's `G3Mixed.capacity_cover` proves the integer interval arithmetic of the proof
of Lemma 6. The proof also uses, without spelling it out, that each interval of the two
inventory tables can be realised by actual bundles ("each interval is sufficient over the
integers"). Here we build the bundles: one column of Table 1 (`upper`), `g` first-group bundles
and `j` second-group bundles, all taken from that column, with exactly `h = g + j - s` chores
`H`, `s + ℓ` chores `R = X` and `s + v` chores `S = Y`. Every table bundle contains exactly one
base (one `H`, or the pair `X, Y`), so these are `h` bases `H`, `s` bases `RS`, `ℓ` additional
`R` and `v` additional `S`.

`lemma6_efx` then combines this with `EFXFrame.table_efx`: the allocation is EFX at every real
cost ratio `r ≥ 2`, also after adding one uniform padding chore `R` to every bundle.
-/

namespace EFXCapacity

open G3Mixed G3Mixed.Item EFXFrame

/-- Total number of copies of chore `e` in a list of bundles. -/
def cnt (e : Item) (F : List (List Item)) : ℕ := (F.map (List.count e)).sum

theorem cnt_append (e : Item) (F G : List (List Item)) : cnt e (F ++ G) = cnt e F + cnt e G := by
  simp [cnt]

theorem cnt_replicate (e : Item) (k : ℕ) (P : List Item) :
    cnt e (List.replicate k P) = k * P.count e := by
  simp [cnt, List.map_replicate, List.sum_replicate]

/-- Bundles for the first group (native `R = X`). -/
def firstBundles (upper : Bool) (i t : ℕ) (g : ℕ) : List (List Item) :=
  if upper then
    -- `i` H-owners take `HR` or `HRR`; `g - i` pair owners take `RS` or `RSR`;
    -- `t` extra `R` beyond the compulsory one per H-owner
    List.replicate (min t i) [H, X, X] ++ List.replicate (i - min t i) [H, X] ++
    List.replicate (t - min t i) [X, Y, X] ++ List.replicate (g - i - (t - min t i)) [X, Y]
  else
    -- `t` H-owners take `HR`, the other H-owners take `H`; pair owners take `RS`
    List.replicate t [H, X] ++ List.replicate (i - t) [H] ++ List.replicate (g - i) [X, Y]

/-- Bundles for the second group (native `S = Y`); `f` H-owners take the foreign `HR`. -/
def secondBundles (upper : Bool) (c f t : ℕ) (j : ℕ) : List (List Item) :=
  if upper then
    List.replicate f [H, X] ++ List.replicate (min t (c - f)) [H, Y, Y] ++
    List.replicate (c - f - min t (c - f)) [H, Y] ++
    List.replicate (t - min t (c - f)) [X, Y, Y] ++
    List.replicate (j - c - (t - min t (c - f))) [X, Y]
  else
    List.replicate f [H, X] ++ List.replicate t [H, Y] ++
    List.replicate (c - f - t) [H] ++ List.replicate (j - c) [X, Y]

/-- **Lemma 6 (Capacity), with the bundles.** Under the hypotheses of the paper's Lemma 6
(`h = n - s ≥ j`, `s ≥ 1`, `0 ≤ v < j`, `0 ≤ ℓ < n`, `g, j ≥ 1`, and the width condition (3)),
one column of Table 1 holds `g` first-group and `j` second-group bundles containing exactly
`h` chores `H`, `s + ℓ` chores `R` and `s + v` chores `S`. -/
theorem lemma6 (g j s l v : ℕ) (hg : 0 < g) (hj : 0 < j) (hs : 0 < s) (hh : j + s ≤ g + j)
    (hl' : l < g + j) (hv' : v < j) (width : l ≤ 2 * g ∨ l + s < 3 * g) :
    ∃ (upper : Bool) (F S : List (List Item)),
      F.length = g ∧ S.length = j ∧
      (∀ P ∈ F, P ∈ table upper true) ∧ (∀ P ∈ S, P ∈ table upper false) ∧
      cnt H (F ++ S) + s = g + j ∧ cnt X (F ++ S) = s + l ∧ cnt Y (F ++ S) = s + v := by
  obtain ⟨upper, i, f, hfit⟩ := capacity_cover (g : ℤ) j s l v (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rcases width with w | w <;> [left; right] <;> omega)
  -- the number of second-group H-owners
  have hc := hfit
  unfold Fits at hc
  cases upper
  · simp only [Bool.false_eq_true, if_false] at hc
    obtain ⟨hi0, hig, hc0, hcj, hf0, hfc, hfl, h1, h2⟩ := hc
    refine ⟨false, firstBundles false i.toNat (l - f).toNat g,
      secondBundles false (g + j - s - i).toNat f.toNat v j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [firstBundles]; omega
    · simp [secondBundles]; omega
    · intro P hP; simp [firstBundles, List.mem_replicate] at hP
      rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    · intro P hP; simp [secondBundles, List.mem_replicate] at hP
      rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    all_goals
      simp only [firstBundles, secondBundles, Bool.false_eq_true, if_false, cnt_append,
        cnt_replicate]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, if_false, if_true]
      omega
  · simp only [if_true] at hc
    obtain ⟨hi0, hig, hc0, hcj, hf0, hfc, hfl, h1, h2, h3, h4⟩ := hc
    obtain ⟨I, rfl⟩ : ∃ I : ℕ, i = I := ⟨i.toNat, by omega⟩
    obtain ⟨Fn, rfl⟩ : ∃ F : ℕ, f = F := ⟨f.toNat, by omega⟩
    obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = g + j - s - I := ⟨(g + j - s - I : ℤ).toNat, by omega⟩
    obtain ⟨T1, hT1⟩ : ∃ T : ℕ, (T : ℤ) = l - Fn - I := ⟨(l - Fn - I : ℤ).toNat, by omega⟩
    obtain ⟨T2, hT2⟩ : ∃ T : ℕ, (T : ℤ) = v - (C - Fn) := ⟨(v - (C - Fn) : ℤ).toNat, by omega⟩
    have hTI : T1 ≤ I + (g - I) := by omega
    have hT2c : T2 ≤ (C - Fn) + (j - C) := by omega
    have hCj : C ≤ j := by omega
    have hIg : I ≤ g := by omega
    have hFC : Fn ≤ C := by omega
    have hT1def : T1 + Fn + I = l := by omega
    have hT2def : T2 + (C - Fn) = v := by omega
    have hCdef : C + I + s = g + j := by omega
    clear h1 h2 h3 h4 hT1 hT2 hC hfit hi0 hig hc0 hcj hf0 hfc hfl
    refine ⟨true, firstBundles true I T1 g, secondBundles true C Fn T2 j,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [firstBundles]; omega
    · simp [secondBundles]; omega
    · intro P hP; simp [firstBundles, List.mem_replicate] at hP
      rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    · intro P hP; simp [secondBundles, List.mem_replicate] at hP
      rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    all_goals
      simp only [firstBundles, secondBundles, if_true, cnt_append, cnt_replicate]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, if_false, if_true]
      omega

/-- **Lemma 6 plus the table: an EFX allocation of the bases.** The allocation of `lemma6`
is EFX at every real cost ratio `r ≥ 2`: every first-group owner (native `X`) and every
second-group owner (native `Y`), after deleting any one chore, costs at most what any bundle of
the allocation costs them. The same holds after any number `p` of uniform rounds of `R = X` are
added to every bundle, which is the restore step for the reserved `R` rounds. -/
theorem lemma6_efx (g j s l v : ℕ) (hg : 0 < g) (hj : 0 < j) (hs : 0 < s) (hh : j + s ≤ g + j)
    (hl' : l < g + j) (hv' : v < j) (width : l ≤ 2 * g ∨ l + s < 3 * g) :
    ∃ (F S : List (List Item)),
      F.length = g ∧ S.length = j ∧
      cnt H (F ++ S) + s = g + j ∧ cnt X (F ++ S) = s + l ∧ cnt Y (F ++ S) = s + v ∧
      ∀ (p : ℕ) (r : ℝ), 2 ≤ r →
        (∀ P ∈ F, ∀ Q ∈ F ++ S, ∀ e ∈ List.replicate p X ++ P,
          bcost r X ((List.replicate p X ++ P).erase e) ≤ bcost r X (List.replicate p X ++ Q)) ∧
        (∀ P ∈ S, ∀ Q ∈ F ++ S, ∀ e ∈ List.replicate p X ++ P,
          bcost r Y ((List.replicate p X ++ P).erase e) ≤ bcost r Y (List.replicate p X ++ Q)) := by
  obtain ⟨upper, F, S, hF, hS, hFt, hSt, h1, h2, h3⟩ :=
    lemma6 g j s l v hg hj hs hh hl' hv' width
  have hQ' : ∀ Q ∈ F ++ S, Q ∈ table upper true ++ table upper false := by
    intro Q hQ
    rcases List.mem_append.mp hQ with hQ | hQ
    · exact List.mem_append_left _ (hFt Q hQ)
    · exact List.mem_append_right _ (hSt Q hQ)
  refine ⟨F, S, hF, hS, h1, h2, h3, fun p r hr => ⟨?_, ?_⟩⟩
  · intro P hP Q hQ e he
    simpa using table_efx_rounds upper true P Q (hFt P hP) (hQ' Q hQ) p e r hr he
  · intro P hP Q hQ e he
    simpa using table_efx_rounds upper false P Q (hSt P hP) (hQ' Q hQ) p e r hr he

end EFXCapacity
