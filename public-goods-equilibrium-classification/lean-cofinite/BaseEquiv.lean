import CoreEq

namespace CofiniteGoods
open scoped Classical
variable {C D A : Type*} [Fintype C] [Fintype D]

def SatisfiesExactOne (formula : C → Fin 3 → A) (value : A → Bool) : Prop :=
  ∀ c, count3 (value (formula c 0)) (value (formula c 1)) (value (formula c 2)) = 1

def wireBits (x : CoreV C D → Bool) : Wires C D → Bool := fun u => x (.inl u)

def NonemptyConnectors (H : SimpleGraph (Wires C D)) : Prop := ∀ w, ∃ u, H.Adj w u

def exactWireCore (H : SimpleGraph (Wires C D)) (n : ℕ) (hn : 3≤n) :
    SimpleGraph (CoreV C D ⊕ PinKeys C D × PinV n) :=
  pinAttached (coreGraph H) coreOwner n hn

theorem center_bonus_pin (x : CoreV C D → Bool)
    (hA : ∀ c, x (.inr (c,0)) = false) (hC : ∀ c, x (.inr (c,3)) = true) (w : Wires C D) :
    centerBonus x w + bit (hasOwnPin w) = 1 := by
  rcases w with (⟨c,b,i⟩|w)
  · cases b
    · change bit (x (.inr (c,0))) + 1 = 1
      rw [hA]; rfl
    · change bit (x (.inr (c,3))) + 0 = 1
      rw [hC]; rfl
  · rfl

theorem adjusted_wire_equations (H : SimpleGraph (Wires C D)) (T : ℕ → Bool) (hT : PrefixOK T)
    (x : CoreV C D → Bool) (hx : PinAdjustedEq (coreGraph H) coreOwner T x) :
    EqualityEquations H T (wireBits x) ∧
    (∀ c, clauseCount x c false ≤ 1) ∧ (∀ c, 1 ≤ clauseCount x c true) := by
  obtain ⟨hW,hA,hC⟩ := (core_equations H T x).mp hx
  have ha (c : C) := (amo_table T hT ..).mp (hA c)
  have hc (c : C) := (or_table T hT ..).mp (hC c)
  refine ⟨?_,fun c => ?_,fun c => (hc c).2.2⟩
  · intro w
    have he := hW w
    rw [Nat.add_assoc,center_bonus_pin x (fun c => (ha c).1) (fun c => (hc c).1),Nat.add_comm] at he
    exact he
  · have h := (ha c).2.1
    change clauseCount x c false + bit (x (.inr (c,1))) = 1 at h
    omega

theorem wires_are_constant {H : SimpleGraph (Wires C D)} {T : ℕ → Bool} (hT : PrefixOK T)
    {x : Wires C D → Bool} (hx : EqualityEquations H T x) (hd : ∀ v, count H x v ≤ 2)
    {u v : Wires C D} (hc : Relation.ReflTransGen H.Adj u v) : x u = x v := by
  induction hc with
  | refl => rfl
  | tail _ he ih => exact ih.trans (equality_adjacent H T hT x hx hd he)

theorem sat_implies_core_equilibrium (formula : C → Fin 3 → A) (H : SimpleGraph (Wires C D))
    (var : Wires C D → A) (ports : ∀ c b i, var (port c b i) = formula c i)
    (hSame : ∀ {u v}, H.Adj u v → var u = var v) (hN : NonemptyConnectors H)
    (hdegree : ∀ x w, count H x w ≤ 2)
    (T : ℕ → Bool) (hT : PrefixOK T) (value : A → Bool) (hSat : SatisfiesExactOne formula value) :
    ∃ x, PinAdjustedEq (coreGraph H) coreOwner T x := by
  let y := fun w => value (var w)
  let x : CoreV C D → Bool := Sum.elim y (fun t => if t.2 = 2 then true else if t.2 = 3 then true else false)
  have hPort (c : C) (b : Bool) (i : Fin 3) : x (.inl (port c b i)) = value (formula c i) :=
    congrArg value (ports c b i)
  have hCount (c : C) (b : Bool) : clauseCount x c b = 1 := by
    unfold clauseCount
    simp only [hPort]
    exact hSat c
  have hEq : EqualityEquations H T y := by
    intro w
    apply (equality_local T hT _ _ (hdegree y w)).mpr
    constructor
    · intro hw
      obtain ⟨u,hu⟩ := hN w
      exact (count_pos_iff H y w).mpr ⟨u,hu,by rw [←hw]; exact congrArg value (hSame hu).symm⟩
    · intro hw
      obtain ⟨u,hu,he⟩ := (count_pos_iff H y w).mp hw
      exact (congrArg value (hSame hu)).trans he
  have hA0 (c : C) : x (.inr (c,0)) = false := rfl
  have hC0 (c : C) : x (.inr (c,3)) = true := rfl
  refine ⟨x,(core_equations H T x).mpr ⟨fun w => ?_, fun c => ?_,fun c => ?_⟩⟩
  · rw [Nat.add_assoc,center_bonus_pin _ hA0 hC0,Nat.add_comm]
    exact hEq w
  · apply (amo_table T hT ..).mpr
    exact ⟨rfl,hCount c false,rfl⟩
  · apply (or_table T hT ..).mpr
    exact ⟨rfl,rfl,(hCount c true).ge⟩

theorem core_equilibrium_implies_sat (formula : C → Fin 3 → A) (H : SimpleGraph (Wires C D))
    (var : Wires C D → A) (ports : ∀ c b i, var (port c b i) = formula c i)
    (hConnect : ∀ u v, var u=var v → Relation.ReflTransGen H.Adj u v)
    (hdegree : ∀ x w, count H x w ≤ 2) (T : ℕ → Bool) (hT : PrefixOK T)
    (x : CoreV C D → Bool) (hx : PinAdjustedEq (coreGraph H) coreOwner T x) :
    ∃ value, SatisfiesExactOne formula value := by
  classical
  obtain ⟨hEq,hA,hC⟩ := adjusted_wire_equations H T hT x hx
  let val : A → Bool := fun a => if h : ∃ w, var w=a then wireBits x h.choose else false
  have he (w : Wires C D) : val (var w) = wireBits x w := by
    have h : ∃ u, var u=var w := ⟨w,rfl⟩
    simp only [val,dif_pos h]
    exact wires_are_constant hT hEq (hdegree _) (hConnect _ _ h.choose_spec)
  have hVal (c : C) (b : Bool) (i : Fin 3) :
      val (formula c i) = x (.inl (port c b i)) := ports c b i ▸ he _
  refine ⟨val,fun c => ?_⟩
  have hCnt (b : Bool) : clauseCount x c b =
      count3 (val (formula c 0)) (val (formula c 1)) (val (formula c 2)) := by
    unfold clauseCount
    rw [hVal c b 0,hVal c b 1,hVal c b 2]
  have ha := hA c
  have hc := hC c
  rw [hCnt] at ha hc
  omega

theorem supplied_connector_realizes_SAT (formula : C → Fin 3 → A) (H : SimpleGraph (Wires C D))
    (var : Wires C D → A) (ports : ∀ c b i, var (port c b i) = formula c i)
    (hSame : ∀ {u v}, H.Adj u v → var u = var v) (hN : NonemptyConnectors H)
    (hConnect : ∀ u v, var u=var v → Relation.ReflTransGen H.Adj u v)
    (hdegree : ∀ x w, count H x w ≤ 2)
    (n : ℕ) (hn : 3≤n) (T : ℕ → Bool) (hT : PrefixOK T) :
    (∃ x, Equilibrium (exactWireCore H n hn) T x) ↔ ∃ value, SatisfiesExactOne formula value := by
  unfold exactWireCore
  rw [pinAttached_all_profiles _ _ _ _ T hT]
  constructor
  · rintro ⟨x,hx⟩
    exact core_equilibrium_implies_sat formula H var ports hConnect hdegree T hT x hx
  · rintro ⟨value,hV⟩
    exact sat_implies_core_equilibrium formula H var ports hSame hN hdegree T hT value hV

end CofiniteGoods
#print axioms CofiniteGoods.supplied_connector_realizes_SAT
