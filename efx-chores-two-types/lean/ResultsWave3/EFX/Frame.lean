import Mathlib
import ResultsWave3.EFX.G3MixedCover

/-!
# Lemma 3 (Single chores and pairs) and the semantics of the bundle-table check

Chore columns after the reductions of Section 2: `H` costs `r` to both groups,
`X` costs 1 to group A and `r` to group B, `Y` costs `r` to A and 1 to B.
The lower cost is scaled to 1. We reuse `G3Mixed.Item` from the supplement file.

* `frame` is Lemma 3 of the paper, for an arbitrary real `r ≥ 1`
  (the paper has `r ≥ 2` at that point).
* `affineOK_sound` and `table_efx` give the Boolean check `G3Mixed.tableOK` of the
  supplement its meaning: every listed deletion inequality holds for every real `r ≥ 2`.
-/

namespace EFXFrame

open G3Mixed G3Mixed.Item

/-- The two agent types. -/
inductive Ty where
  | A | B
  deriving DecidableEq

/-- The native (cost-one) chore of each type. -/
def native : Ty → Item
  | .A => X
  | .B => Y

/-- Cost of one chore to an owner whose native chore is `nat`: 1 for `nat`, `r` otherwise.
`H` is never native, so it always costs `r`. -/
def icost (r : ℝ) (nat : Item) (e : Item) : ℝ := if e = nat then 1 else r

/-- Additive bundle cost. -/
def bcost (r : ℝ) (nat : Item) (l : List Item) : ℝ := (l.map (icost r nat)).sum

theorem bcost_cons (r : ℝ) (nat e : Item) (l : List Item) :
    bcost r nat (e :: l) = icost r nat e + bcost r nat l := by
  simp [bcost]

theorem bcost_append (r : ℝ) (nat : Item) (l m : List Item) :
    bcost r nat (l ++ m) = bcost r nat l + bcost r nat m := by
  simp [bcost]

theorem one_le_icost {r : ℝ} (hr : 1 ≤ r) (nat e : Item) : 1 ≤ icost r nat e := by
  unfold icost; split_ifs <;> linarith

theorem length_le_bcost {r : ℝ} (hr : 1 ≤ r) (nat : Item) (l : List Item) :
    (l.length : ℝ) ≤ bcost r nat l := by
  induction l with
  | nil => simp [bcost]
  | cons e t ih =>
    rw [bcost_cons]; simp only [List.length_cons, Nat.cast_succ]
    linarith [one_le_icost hr nat e]

theorem bcost_erase {r : ℝ} (nat : Item) {e : Item} {l : List Item} (h : e ∈ l) :
    bcost r nat (l.erase e) = bcost r nat l - icost r nat e := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases hae : a = e
    · subst hae; simp [bcost_cons]
    · have ht : e ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hae
        · exact h
      rw [List.erase_cons_tail (by simpa using hae), bcost_cons, bcost_cons, ih ht]; ring

/-- If an owner's cost exceeds every rival's by at most one, the allocation is EFX for that
owner, because every chore costs at least one. -/
theorem unit_imp_efx {r : ℝ} (hr : 1 ≤ r) (nat : Item) {P Q : List Item}
    (h : bcost r nat P - 1 ≤ bcost r nat Q) :
    ∀ e ∈ P, bcost r nat (P.erase e) ≤ bcost r nat Q := by
  intro e he
  rw [bcost_erase nat he]
  linarith [one_le_icost hr nat e]

/-- Both types value a single `H` at `r` and an `XY` pair at `r + 1`. -/
theorem base_costs (r : ℝ) (t : Ty) (l : List Item) :
    bcost r (native t) (H :: l) = r + bcost r (native t) l ∧
    bcost r (native t) (X :: Y :: l) = r + 1 + bcost r (native t) l := by
  cases t <;> simp [bcost_cons, icost, native] <;> ring

/-- **Lemma 3 (Single chores and pairs).** Start from a partial allocation of native items
satisfying the unit bound `c_t(P) - 1 ≤ c_t(Q)` for every owner. Give an `H` to every bundle in
`S` and an `XY` pair to every other bundle, where every bundle in `S` is at least as large
(by cardinality) as every bundle outside `S`. The result satisfies the unit bound and is EFX. -/
theorem frame {ι : Type*} {r : ℝ} (hr : 1 ≤ r) (own : ι → Ty) (P : ι → List Item)
    (S : ι → Prop) [DecidablePred S]
    (hnat : ∀ i, ∀ e ∈ P i, e = native (own i))
    (hunit : ∀ i k, bcost r (native (own i)) (P i) - 1 ≤ bcost r (native (own i)) (P k))
    (hbig : ∀ i k, ¬ S i → S k → (P i).length ≤ (P k).length) :
    let P' : ι → List Item := fun i => if S i then H :: P i else X :: Y :: P i
    (∀ i k, bcost r (native (own i)) (P' i) - 1 ≤ bcost r (native (own i)) (P' k)) ∧
    (∀ i k, ∀ e ∈ P' i,
      bcost r (native (own i)) ((P' i).erase e) ≤ bcost r (native (own i)) (P' k)) := by
  intro P'
  have unit : ∀ i k, bcost r (native (own i)) (P' i) - 1 ≤ bcost r (native (own i)) (P' k) := by
    intro i k
    have own_len : bcost r (native (own i)) (P i) = ((P i).length : ℝ) := by
      have : ∀ l : List Item, (∀ e ∈ l, e = native (own i)) →
          bcost r (native (own i)) l = (l.length : ℝ) := by
        intro l hl
        induction l with
        | nil => simp [bcost]
        | cons e t ih =>
          rw [bcost_cons, ih (fun x hx => hl x (by simp [hx]))]
          simp [icost, hl e (by simp)]; ring
      exact this _ (hnat i)
    obtain ⟨hHi, hPi⟩ := base_costs r (own i) (P i)
    obtain ⟨hHk, hPk⟩ := base_costs r (own i) (P k)
    have hu := hunit i k
    simp only [P']
    by_cases hi : S i <;> by_cases hk : S k <;> simp only [hi, hk, if_true, if_false]
    · rw [hHi, hHk]; linarith
    · rw [hHi, hPk]; linarith
    · -- the only comparison whose left side gains more: pair recipient vs `H` recipient
      rw [hPi, hHk]
      have hlen := hbig i k hi hk
      have := length_le_bcost hr (native (own i)) (P k)
      have : ((P i).length : ℝ) ≤ ((P k).length : ℝ) := by exact_mod_cast hlen
      linarith
    · rw [hPi, hPk]; linarith
  exact ⟨unit, fun i k => unit_imp_efx hr _ (unit i k)⟩

/-- Adding the same inventory `W` to every bundle preserves the unit bound
(last sentence of the proof of Lemma 3). -/
theorem uniform_add {r : ℝ} (nat : Item) (W P Q : List Item)
    (h : bcost r nat P - 1 ≤ bcost r nat Q) :
    bcost r nat (W ++ P) - 1 ≤ bcost r nat (W ++ Q) := by
  rw [bcost_append, bcost_append]; linarith

/-! ## Semantics of the bundle-table check `G3Mixed.tableOK` -/

theorem bcost_eq (r : ℝ) (nat : Item) (l : List Item) :
    bcost r nat l = (l.count nat : ℝ) + ((l.length - l.count nat : ℕ) : ℝ) * r := by
  have hle : l.count nat ≤ l.length := List.count_le_length
  rw [Nat.cast_sub hle]
  induction l with
  | nil => simp [bcost]
  | cons e t ih =>
    have hle' : t.count nat ≤ t.length := List.count_le_length
    rw [bcost_cons, ih hle']
    by_cases he : e = nat
    · subst he; simp [icost]; ring
    · simp [icost, he]; ring

/-- `G3Mixed.affineOK` is sound: if it returns `true`, the comparison holds at every real
cost ratio `r ≥ 2`, for an owner whose native chore is `nat`. -/
theorem affineOK_sound {nat : Item} {s t : List Item} (h : affineOK nat s t = true)
    {r : ℝ} (hr : 2 ≤ r) : bcost r nat s ≤ bcost r nat t := by
  unfold affineOK at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [bcost_eq, bcost_eq]
  have hs : s.count nat ≤ s.length := List.count_le_length
  have ht : t.count nat ≤ t.length := List.count_le_length
  set a := s.length - s.count nat with ha
  set b := t.length - t.count nat with hb
  have e1 : (s.count nat : ℝ) = s.length - a := by
    rw [ha, Nat.cast_sub hs]; ring
  have e2 : (t.count nat : ℝ) = t.length - b := by
    rw [hb, Nat.cast_sub ht]; ring
  have h1' : (a : ℝ) ≤ b := by exact_mod_cast h1
  have h2' : (s.length : ℝ) + a ≤ t.length + b := by exact_mod_cast h2
  rw [e1, e2]
  nlinarith

/-- The Boolean content of `G3Mixed.all_table_removals`, unpacked into quantifiers. -/
theorem table_affine (upper rich pad : Bool) :
    let add := fun (v : List Item) => if pad then X :: v else v
    ∀ own ∈ table upper rich, ∀ rival ∈ table upper true ++ table upper false,
      ∀ e ∈ add own, affineOK (if rich then X else Y) ((add own).erase e) (add rival) = true := by
  intro add
  have h := all_table_removals
  simp only [tableOK, List.all_eq_true] at h
  exact h upper (by cases upper <;> simp) rich (by cases rich <;> simp) pad
    (by cases pad <;> simp)

/-- **Local deletion inequalities of the bundle table, for every real `r ≥ 2`.**
For each column (`upper = false`: threshold `T = r`; `upper = true`: `T = r + 1`), each owner
group (`rich = true`: the first group, native `X`; `rich = false`: the second group, native
`Y`), with or without one uniform padding chore `X`, every owned table bundle, every rival
table bundle of the same column, and every chore deleted from the owned bundle, the owner's
cost after the deletion is at most the owner's cost of the rival bundle. -/
theorem table_efx (upper rich pad : Bool) (own rival : List Item)
    (hown : own ∈ table upper rich) (hrival : rival ∈ table upper true ++ table upper false)
    (e : Item) (r : ℝ) (hr : 2 ≤ r) :
    let add := fun (v : List Item) => if pad then X :: v else v
    e ∈ add own →
      bcost r (if rich then X else Y) ((add own).erase e) ≤
        bcost r (if rich then X else Y) (add rival) := by
  intro add he
  exact affineOK_sound (table_affine upper rich pad own hown rival hrival e he) hr


/-- **Any number of uniform rounds of `R`.** The one-pad check of `table_efx` covers every
number `p` of reserved uniform rounds of `X` restored to all bundles (the cancellation argument
in the completion of the proof of Theorem 1). -/
theorem table_efx_rounds (upper rich : Bool) (own rival : List Item)
    (hown : own ∈ table upper rich) (hrival : rival ∈ table upper true ++ table upper false)
    (p : ℕ) (e : Item) (r : ℝ) (hr : 2 ≤ r) :
    e ∈ List.replicate p X ++ own →
      bcost r (if rich then X else Y) ((List.replicate p X ++ own).erase e) ≤
        bcost r (if rich then X else Y) (List.replicate p X ++ rival) := by
  intro he
  set nat := if rich then X else Y
  rw [bcost_erase nat he, bcost_append, bcost_append]
  by_cases heo : e ∈ own
  · have h := table_efx upper rich false own rival hown hrival e r hr heo
    simp only [Bool.false_eq_true, if_false] at h
    rw [bcost_erase nat heo] at h
    linarith
  · have hep : e ∈ List.replicate p X := by
      rcases List.mem_append.mp he with h | h
      · exact h
      · exact absurd h heo
    obtain ⟨hp, rfl⟩ := List.mem_replicate.mp hep
    have h := table_efx upper rich true own rival hown hrival X r hr (by simp)
    simp only [if_true] at h
    rw [bcost_erase nat (by simp), bcost_cons, bcost_cons] at h
    have hrep : bcost r nat (List.replicate p X) = p * icost r nat X := by
      simp [bcost, List.map_replicate, List.sum_replicate]
    rw [hrep]
    have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    nlinarith

end EFXFrame
