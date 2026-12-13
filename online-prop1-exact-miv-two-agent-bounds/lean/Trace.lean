import State

namespace OnlinePropOne
open Real
open scoped Classical

noncomputable def run (p : Pair) (S : State) : List Pair → State
  | [] => S
  | v::tail => run p (advance p S v) tail

def StreamOK (p : Pair) (goods : List Pair) : Prop := ∀ v∈goods, ItemOK p v

def MaximaExact (p : Pair) (goods : List Pair) : Prop :=
  ∀ i, 0<p i → ∃ v∈goods, v i=p i

theorem run_sound (p : Pair) (hP : ∀ i, 0≤p i) (goods : List Pair)
    (hG : StreamOK p goods) (S : State) (hS : Sound p S) : Sound p (run p S goods) := by
  induction goods generalizing S with
  | nil => exact hS
  | cons v tail ih =>
    exact ih (fun w hw => hG w (List.mem_cons_of_mem v hw)) _ (advance_sound p S v hP (hG v (by simp)) hS)

theorem run_seen (p : Pair) (goods : List Pair) (S : State) (i : Agent) :
    (run p S goods).seen i=true ↔ S.seen i=true ∨ ∃ v∈goods, v i=p i := by
  induction goods generalizing S with
  | nil => simp [run]
  | cons v tail ih =>
    rw [run,ih,advance_seen]
    constructor
    · rintro ((hS|hV)|⟨w,hw,he⟩)
      · exact Or.inl hS
      · exact Or.inr ⟨v,by simp,hV⟩
      · exact Or.inr ⟨w,List.mem_cons_of_mem v hw,he⟩
    · rintro (hS|⟨w,hw,he⟩)
      · exact Or.inl (Or.inl hS)
      · rcases List.mem_cons.mp hw with (rfl|ht)
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨w,ht,he⟩

theorem run_zero_prediction (p : Pair) (goods : List Pair) (i : Agent) (hp : p i=0)
    (hG : StreamOK p goods) (S : State) (ht : S.tot i=0) (ho : S.own i=0) (hm : S.missed i=0) :
    (run p S goods).tot i=0 ∧ (run p S goods).own i=0 ∧ (run p S goods).missed i=0 := by
  induction goods generalizing S with
  | nil => exact ⟨ht,ho,hm⟩
  | cons v tail ih =>
    have hV := hG v (List.mem_cons_self) i
    have hz : v i=0 := le_antisymm (hp ▸ hV.2) hV.1
    apply ih (fun w hw => hG w (List.mem_cons_of_mem v hw))
    · simp [advance,step,ht,hz]
    · simp [advance,step,ho,gained,hz]
    · simp [advance,step,hm,hz]

/-- Exact two-agent PROP1 lower guarantee on every stream, no horizon.
The state tracks actual assigned utility, total value and maximum missed value. -/
theorem exact_max_two_agent_guarantee (p : Pair) (hP : ∀ i, 0≤p i)
    (goods : List Pair) (hG : StreamOK p goods) (hExact : MaximaExact p goods) :
    let final := run p initial goods
    ∀ i, (2*rho)*(final.tot i/2) ≤ final.own i+final.missed i := by
  intro S i
  have hS : Sound p S := run_sound p hP goods hG initial (initial_sound p)
  have hs0 := slack_nonnegative (slack p S) hS.potential_le i
  by_cases hp : p i=0
  · have hZ := run_zero_prediction p goods i hp hG initial rfl rfl rfl
    change S.tot i=0 ∧ S.own i=0 ∧ S.missed i=0 at hZ
    rw [hZ.1,hZ.2.1,hZ.2.2]
    norm_num
  · have hPos : 0<p i := lt_of_le_of_ne (hP i) (Ne.symm hp)
    have hSeen : S.seen i=true := (run_seen p goods initial i).mpr (Or.inr (hExact i hPos))
    have hTot := hS.total i
    have hPay := hS.reserve_pay i
    simp only [hSeen,if_true] at hTot hPay
    simp only [slack,hp,if_false] at hs0
    have hDiv := (le_div_iff₀ hPos).mp hs0
    rw [zero_mul] at hDiv
    have hSl : rho*S.tot i≤ p i+S.ordinaryOwn i := by
      rw [hTot]
      have he : p i+S.ordinaryTot i=S.ordinaryTot i+p i := add_comm _ _
      rw [←he]
      linarith
    calc
      (2*rho)*(S.tot i/2) = rho*S.tot i := by ring
      _ ≤ p i+S.ordinaryOwn i := hSl
      _ ≤ S.own i+S.missed i := by rwa [add_comm]

theorem two_agent_coefficient_exact : 2*rho = 2*Real.log (3/2)/Real.log 3 := by
  unfold rho lambda
  ring

theorem online_marks_first_maximum (p : Pair) (past : List Pair) (v : Pair) (i : Agent) :
    firstMaximum p (run p initial past) v i=true ↔ v i=p i ∧ ∀ u∈past, u i≠p i := by
  have hh : (run p initial past).seen i=true ↔ ∃ u∈past, u i=p i := by
    simpa only [show initial.seen i=false by rfl,Bool.false_eq_true,false_or] using run_seen p past initial i
  simp only [firstMaximum,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.eq_false_iff]
  constructor
  · rintro ⟨hn,hv⟩
    exact ⟨hv,fun u hu he => hn (hh.mpr ⟨u,hu,he⟩)⟩
  · rintro ⟨hv,hu⟩
    refine ⟨fun hs => ?_,hv⟩
    obtain ⟨u,hm,he⟩ := hh.mp hs
    exact hu u hm he

theorem factor_strictly_above_19_over_30 : (19:ℝ)/30 < 2*rho := by
  have ht : (3:ℝ)^19 < (3/2:ℝ)^60 := by norm_num
  have hL := Real.log_lt_log (by positivity : 0<(3:ℝ)^19) ht
  rw [Real.log_pow,Real.log_pow] at hL
  norm_num at hL
  have hR : (19:ℝ)/60 < rho := by
    unfold rho
    apply (lt_div_iff₀ lambda_pos).mpr
    unfold lambda
    linarith
  linarith

end OnlinePropOne
#print axioms OnlinePropOne.exact_max_two_agent_guarantee
#print axioms OnlinePropOne.two_agent_coefficient_exact

#print axioms OnlinePropOne.online_marks_first_maximum
#print axioms OnlinePropOne.factor_strictly_above_19_over_30
