import Elimination

namespace CyclicBuckets.WidthFour

abbrev Side := Fin 3
abbrev Person := Fin 4
abbrev Vertex := Side × Person
abbrev Tuple := Person × Person × Person

def successor (s : Side) : Side := ⟨(s.val+1)%3,Nat.mod_lt _ (by decide)⟩

def secondInside (i : Person) : Person := if i = 0 then 1 else 0

/-- The exact companion fixture: inside labels 0/1, outside labels 2/3. -/
def preferences (s : Side) (i : Person) : List Person :=
  if 2 ≤ i.val then [0,2,3,1]
  else if s = 0 then [secondInside i,2,3,i]
  else [i,2,3,secondInside i]

def rank (s : Side) (i j : Person) : ℕ := (preferences s i).idxOf j

theorem strict_complete_preferences :
    ∀ s : Side, ∀ i : Person, (preferences s i).Perm [0,1,2,3] := by decide +kernel

def firstChoice (v : Vertex) : Vertex :=
  (successor v.1,(preferences v.1 v.2).headD 0)

def cycle : List Vertex := [(0,0),(1,1),(2,1),(0,1),(1,0),(2,0)]

theorem exact_top_cycle : cycle.Nodup ∧ cycle.length = 6 ∧
    (∀ i : Fin 6, firstChoice (cycle.getD i.val (0,0)) =
      cycle.getD ((i.val+1)%6) (0,0)) ∧
    (∀ v : Vertex, v ∉ cycle → firstChoice v ∈ cycle) := by
  decide +kernel

def tupleAt (t : Tuple) (s : Side) : Person :=
  if s=0 then t.1 else if s=1 then t.2.1 else t.2.2

def coalesce (l : List Vertex) : Tuple :=
  ((l.find? (fun v => v.1 = 0)).map Prod.snd |>.getD 0,
   (l.find? (fun v => v.1 = 1)).map Prod.snd |>.getD 0,
   (l.find? (fun v => v.1 = 2)).map Prod.snd |>.getD 0)

/-- Cutting the inside 6-cycle at one of the three side positions. -/
def cut (s : Side) : List Tuple :=
  let z := cycle.drop s.val ++ cycle.take s.val
  [coalesce (z.take 3),coalesce (z.drop 3)]

def outside (b : Bool) : Person := if b then 3 else 2

def completion (s : Side) (b c : Bool) : List Tuple :=
  cut s ++ [(2,outside b,outside c),(3,outside (!b),outside (!c))]

def ValidMatching (M : List Tuple) : Prop :=
  ∀ s : Side, (M.map (fun t => tupleAt t s)).Perm [0,1,2,3]

def assigned (M : List Tuple) (s : Side) (i : Person) : Person :=
  ((M.find? (fun t => tupleAt t s = i)).map (fun t => tupleAt t (successor s))).getD 0

def AllImprove (M : List Tuple) (t : Tuple) : Prop :=
  ∀ s : Side,
    rank s (tupleAt t s) (tupleAt t (successor s)) <
      rank s (tupleAt t s) (assigned M s (tupleAt t s))

/-- All 3 contiguous cut positions and all 4 residual complete matchings. -/
theorem all_contiguous_completions_blocked :
    ∀ s : Side, ∀ b c : Bool, ValidMatching (completion s b c) ∧
      ∃ t : Tuple, AllImprove (completion s b c) t := by
  unfold ValidMatching AllImprove
  decide +kernel

def stableWitness : List Tuple := [(0,1,0),(1,0,3),(2,2,2),(3,3,1)]

/-- The same profile has a stable matching. The counterexample is to
the specified first-cycle-cut procedure, not to width-four existence. -/
theorem width_four_profile_is_matchable :
    ValidMatching stableWitness ∧ ∀ t : Tuple, ¬ AllImprove stableWitness t := by
  unfold ValidMatching AllImprove
  decide +kernel

end CyclicBuckets.WidthFour

#print axioms CyclicBuckets.WidthFour.strict_complete_preferences
#print axioms CyclicBuckets.WidthFour.exact_top_cycle
#print axioms CyclicBuckets.WidthFour.all_contiguous_completions_blocked
#print axioms CyclicBuckets.WidthFour.width_four_profile_is_matchable
