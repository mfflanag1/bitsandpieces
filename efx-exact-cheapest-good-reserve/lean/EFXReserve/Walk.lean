import Mathlib.Tactic

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Integer signed weights with a real potential cap on each arc. For
the reserve algorithm, only currently positive sources may send arcs.
The list of arc sources is in reverse order, near-end source first. -/
def walkScore (w : I → I → ℤ) (d : I → ℤ) : I → List I → ℤ
  | i, [] => d i
  | i, j :: js => walkScore w d j js + w i j

def gain (w : I → I → ℤ) : I → List I → I → ℤ
  | i, [], s => w i s
  | i, j :: js, s => gain w j js s + w i j

private theorem score_cut (w : I → I → ℤ) (d : I → ℤ) (i s : I) (pre post : List I) :
    walkScore w d i (pre ++ s :: post) = walkScore w d s post + gain w i pre s := by
  induction pre generalizing i with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append,walkScore,gain,ih]
    ring

private theorem gain_le_potential (w : I → I → ℤ) (potential : I → ℝ)
    (hw : ∀ i j, (w i j : ℝ) ≤ potential j - potential i)
    (i s : I) (pre : List I) :
    (gain w i pre s : ℝ) ≤ potential s - potential i := by
  induction pre generalizing i with
  | nil => exact hw i s
  | cons j js ih =>
    simp only [gain,Int.cast_add]
    linarith [ih j, hw i j]

private theorem loop_nonpositive (w : I → I → ℤ) (potential : I → ℝ)
    (hw : ∀ i j, (w i j : ℝ) ≤ potential j - potential i)
    (i : I) (mid : List I) : gain w i mid i ≤ 0 := by
  exact_mod_cast (by simpa only [sub_self] using gain_le_potential w potential hw i i mid :
    (gain w i mid i : ℝ) ≤ 0)

private theorem split_duplicate (L : List I) (hn : ¬ L.Nodup) :
    ∃ a pre mid tail, L = pre ++ (a :: (mid ++ (a :: tail))) := by
  induction L with
  | nil => simp at hn
  | cons a L ih =>
    by_cases ha : a ∈ L
    · obtain ⟨mid,tail,he⟩ := List.append_of_mem ha
      exact ⟨a,[],mid,tail,by simp [he]⟩
    · have hn' : ¬ L.Nodup := fun h => hn (List.nodup_cons.mpr ⟨ha,h⟩)
      obtain ⟨b,pre,mid,tail,he⟩ := ih hn'
      exact ⟨b,a::pre,mid,tail,by simp [he]⟩

/-- Erase every repeated vertex without decreasing the score. Each deleted
part is a closed walk, whose nonpositivity follows from the arc potential.
No new active source is introduced. -/
theorem erase_cycles (w : I → I → ℤ) (potential : I → ℝ)
    (hw : ∀ i j, (w i j : ℝ) ≤ potential j - potential i)
    (d : I → ℤ) (active : Finset I) (i : I) (L : List I)
    (hL : ∀ j ∈ L, j ∈ active) :
    ∃ P : List I, (i :: P).Nodup ∧ (∀ j ∈ P, j ∈ active) ∧
      walkScore w d i L ≤ walkScore w d i P := by
  by_cases hi : i ∈ L
  · obtain ⟨pre,post,he⟩ := List.append_of_mem hi
    have hp : ∀ j ∈ post, j ∈ active := fun j hj => hL j (by simp [he,hj])
    obtain ⟨P,h1,h2,h3⟩ := erase_cycles w potential hw d active i post hp
    have hs : walkScore w d i L ≤ walkScore w d i post := by
      rw [he,score_cut]
      linarith [loop_nonpositive w potential hw i pre]
    exact ⟨P,h1,h2,hs.trans h3⟩
  · by_cases hn : L.Nodup
    · exact ⟨L,List.nodup_cons.mpr ⟨hi,hn⟩,hL,le_rfl⟩
    · obtain ⟨a,pre,mid,post,he⟩ := split_duplicate L hn
      let T := pre ++ a :: post
      have ht : ∀ j ∈ T, j ∈ active := by
        intro j hj
        simp only [T,List.mem_append,List.mem_cons] at hj
        apply hL j
        simp only [he,List.mem_append,List.mem_cons]
        tauto
      obtain ⟨P,h1,h2,h3⟩ := erase_cycles w potential hw d active i T ht
      have hs : walkScore w d i L ≤ walkScore w d i T := by
        rw [he,score_cut,score_cut]
        dsimp [T]
        rw [score_cut]
        linarith [loop_nonpositive w potential hw a mid]
      exact ⟨P,h1,h2,hs.trans h3⟩
termination_by L.length
decreasing_by all_goals (simp [he] <;> omega)

private theorem simple_length (i : I) (P : List I) (h : (i :: P).Nodup) :
    P.length ≤ Fintype.card I - 1 := by
  have he : (i :: P).toFinset.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup h]
    rfl
  have hb := Finset.card_le_univ ((i :: P).toFinset)
  omega

noncomputable def relax (w : I → I → ℤ) (active : Finset I) (d : I → ℤ) (i : I) : ℤ :=
  (Finset.univ : Finset I).sup' Finset.univ_nonempty
    (fun j => if j ∈ active then max (d i) (d j + w i j) else d i)

noncomputable def rounds (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) : ℕ → I → ℤ
  | 0 => d
  | n+1 => relax w A (rounds w A d n)

theorem relax_ge (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) (i : I) :
    d i ≤ relax w A d i := by
  have hh := Finset.le_sup' (s := (Finset.univ : Finset I))
    (fun j => if j ∈ A then max (d i) (d j + w i j) else d i) (Finset.mem_univ i)
  exact (show d i ≤ (if i ∈ A then max (d i) (d i + w i i) else d i) by split <;> simp).trans hh

theorem relax_edge (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) (i j : I)
    (hj : j ∈ A) : d j + w i j ≤ relax w A d i := by
  have hh := Finset.le_sup' (s := (Finset.univ : Finset I))
    (fun u => if u ∈ A then max (d i) (d u + w i u) else d i) (Finset.mem_univ j)
  rw [if_pos hj] at hh
  exact (le_max_right _ _).trans hh

theorem rounds_ge (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) (n : ℕ) (i : I) :
    d i ≤ rounds w A d n i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (relax_ge w A _ i)

theorem rounds_upper (w : I → I → ℤ) (A : Finset I) (d u : I → ℤ) (n : ℕ)
    (hdu : ∀ i, d i ≤ u i) (hu : ∀ i j, j ∈ A → u j + w i j ≤ u i) (i : I) :
    rounds w A d n i ≤ u i := by
  induction n generalizing i with
  | zero => exact hdu i
  | succ n ih =>
    refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro j _
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      exact max_le (ih i) ((add_le_add_left (ih j) _).trans (hu i j hj))
    · simpa only [if_neg hj] using ih i

theorem path_le_rounds (w : I → I → ℤ) (A : Finset I) (d : I → ℤ)
    (n : ℕ) (i : I) (L : List I) (hL : ∀ j ∈ L, j ∈ A) (hlen : L.length ≤ n) :
    walkScore w d i L ≤ rounds w A d n i := by
  induction n generalizing i L with
  | zero =>
    cases L with
    | nil => exact le_rfl
    | cons j js => simp at hlen
  | succ n ih =>
    cases L with
    | nil => exact rounds_ge w A d _ i
    | cons j js =>
      have h' : js.length ≤ n := Nat.le_of_succ_le_succ hlen
      have hold := ih j js (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h'
      exact (add_le_add_left hold _).trans (relax_edge w A _ i j (hL j (by simp)))

theorem rounds_attained (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) (n : ℕ) (i : I) :
    ∃ L : List I, (∀ j ∈ L, j ∈ A) ∧ L.length ≤ n ∧ rounds w A d n i = walkScore w d i L := by
  classical
  induction n generalizing i with
  | zero => exact ⟨[], by simp, by simp, rfl⟩
  | succ n ih =>
    let f := fun j => if j ∈ A then max (rounds w A d n i)
      (rounds w A d n j + w i j) else rounds w A d n i
    obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) f
    change rounds w A d (n+1) i = f j at he
    by_cases hj : j ∈ A
    · dsimp [f] at he
      rw [if_pos hj] at he
      by_cases hv : rounds w A d n i ≤ rounds w A d n j + w i j
      · obtain ⟨L,hL,hlen,hvL⟩ := ih j
        refine ⟨j::L,?_ ,Nat.succ_le_succ hlen,?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl|he
          · exact hj
          · exact hL k he
        · rw [he,max_eq_right hv,walkScore,hvL]
      · obtain ⟨L,hL,hlen,hvL⟩ := ih i
        exact ⟨L,hL,hlen.trans (Nat.le_succ _),by rw [he,max_eq_left (le_of_not_ge hv),hvL]⟩
    · have he' : rounds w A d (n+1) i = rounds w A d n i := by simpa [f,hj] using he
      obtain ⟨L,hL,hlen,hvL⟩ := ih i
      exact ⟨L,hL,hlen.trans (Nat.le_succ _),he'.trans hvL⟩

noncomputable def close (w : I → I → ℤ) (A : Finset I) (d : I → ℤ) : I → ℤ :=
  rounds w A d (Fintype.card I - 1)

/-- Exactly n−1 rounds (n is the number of vertices) suffice for
closure of the active signed constraints. -/
theorem close_edge (w : I → I → ℤ) (potential : I → ℝ)
    (hw : ∀ i j, (w i j : ℝ) ≤ potential j - potential i)
    (A : Finset I) (d : I → ℤ) (i j : I) (hj : j ∈ A) :
    close w A d j + w i j ≤ close w A d i := by
  obtain ⟨L,hL,_,he⟩ := rounds_attained w A d (Fintype.card I - 1) j
  have hv : ∀ k ∈ j :: L, k ∈ A := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hj
    · exact hL k hk
  obtain ⟨P,hP,hPA,hscore⟩ := erase_cycles w potential hw d A i (j :: L) hv
  unfold close
  rw [he]
  exact hscore.trans (path_le_rounds w A d _ i P hPA (simple_length i P hP))

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.close_edge
