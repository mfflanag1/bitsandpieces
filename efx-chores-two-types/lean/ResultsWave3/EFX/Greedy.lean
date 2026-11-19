import Mathlib

/-!
# Descending-cost greedy scheduling gives EFX for one cost row

Paper, Section 2, "Reductions": with one cost row, assign chores in descending
cost to a least-loaded agent. Before each agent's last assignment its load was at
most every final load, and its last chore has minimum cost in its bundle.

The same rule is used inside one group in Lemma 5 (Marking) and in Appendix A.
Here the rule is an inductive relation: ties are broken arbitrarily, so the
theorem covers every run of the rule.
-/

namespace EFXGreedy

variable {α ι : Type*} [DecidableEq ι] (c : α → ℝ)

/-- Cost of a bundle under the single cost row `c`. -/
def load (l : List α) : ℝ := (l.map c).sum

/-- `Greedy l alloc`: processing the chores of `l` in order, each one is given to a
bundle of least current load; `alloc` is the resulting allocation. -/
inductive Greedy : List α → (ι → List α) → Prop
  | nil : Greedy [] (fun _ => [])
  | step {l : List α} {alloc : ι → List α} (e : α) (i : ι) :
      Greedy l alloc → (∀ k, load c (alloc i) ≤ load c (alloc k)) →
      Greedy (l ++ [e]) (Function.update alloc i (e :: alloc i))

/-- EFX for chores with one cost row: deleting any one chore from an owner's bundle
leaves a cost at most the cost of every bundle. -/
def EFX [DecidableEq α] (alloc : ι → List α) : Prop :=
  ∀ i k, ∀ e ∈ alloc i, load c ((alloc i).erase e) ≤ load c (alloc k)

omit [DecidableEq ι] in
theorem load_cons (e : α) (l : List α) : load c (e :: l) = c e + load c l := by
  simp [load]

omit [DecidableEq ι] in
theorem load_erase [DecidableEq α] {e : α} {l : List α} (h : e ∈ l) :
    load c (l.erase e) = load c l - c e := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases hae : a = e
    · subst hae; simp [load_cons]
    · have ht : e ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hae
        · exact h
      rw [List.erase_cons_tail (by simpa using hae), load_cons, load_cons, ih ht]; ring

theorem Greedy.mem {l : List α} {alloc : ι → List α} (h : Greedy c l alloc) :
    ∀ i, ∀ e ∈ alloc i, e ∈ l := by
  induction h with
  | nil => intro i e he; simp at he
  | step e i _ _ ih =>
    intro k x hx
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_append_left _ (ih _ _ hx)
    · rw [Function.update_of_ne hk] at hx
      exact List.mem_append_left _ (ih _ _ hx)

/-- Main statement in the subtraction form: `load P - c e ≤ load Q`. -/
theorem Greedy.efx_sub {l : List α} {alloc : ι → List α} (h : Greedy c l alloc)
    (hnn : ∀ e ∈ l, 0 ≤ c e) (hsort : l.Pairwise (fun a b => c b ≤ c a)) :
    ∀ i k, ∀ e ∈ alloc i, load c (alloc i) - c e ≤ load c (alloc k) := by
  induction h with
  | nil => intro i k e he; simp at he
  | @step l alloc e i hg hmin ih =>
    rw [List.pairwise_append] at hsort
    obtain ⟨hs, -, hlast⟩ := hsort
    have hce : ∀ a ∈ l, c e ≤ c a := fun a ha => hlast a ha e (by simp)
    have hnn' : ∀ a ∈ l, 0 ≤ c a := fun a ha => hnn a (List.mem_append_left _ ha)
    have hne : 0 ≤ c e := hnn e (by simp)
    have ih' := ih hnn' hs
    have hmem := hg.mem
    -- loads only grow
    have grow : ∀ k, load c (alloc k) ≤ load c (Function.update alloc i (e :: alloc i) k) := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [load_cons, hne]
      · rw [Function.update_of_ne hk]
    intro p k x hx
    by_cases hp : p = i
    · subst hp
      simp only [Function.update_self, List.mem_cons] at hx ⊢
      have hcx : c e ≤ c x := by
        rcases hx with rfl | hx
        · exact le_rfl
        · exact hce x (hmem _ _ hx)
      rw [load_cons]
      linarith [hmin k, grow k]
    · rw [Function.update_of_ne hp] at hx ⊢
      linarith [ih' p k x hx, grow k]

/-- **Greedy EFX.** Any run of the descending-cost least-loaded rule on nonnegative
costs produces an EFX allocation. -/
theorem Greedy.efx [DecidableEq α] {l : List α} {alloc : ι → List α} (h : Greedy c l alloc)
    (hnn : ∀ e ∈ l, 0 ≤ c e) (hsort : l.Pairwise (fun a b => c b ≤ c a)) :
    EFX c alloc := by
  intro i k e he
  rw [load_erase c he]
  exact h.efx_sub c hnn hsort i k e he

end EFXGreedy
