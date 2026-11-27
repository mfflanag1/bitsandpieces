import WithholdingNetworks.Skel.DefsHier

/-!
# Definitions: the acyclic network of Appendix E (`app:dag`)

Manuscript l. 2032–2153. One *module* with terminals `s₀, s₁` has vertices `l_σ, u_j, v_j, r_τ`
(`σ, τ < R`, `j < m`) and edges `s₀l_σ, l_σu_j, u_jv_j, v_jr_τ, r_τs₁`; `k` modules are put in
series by identifying consecutive terminals, so the terminals are `s_0, …, s_k`, the source is
`s_0` and the sink is `s_k`. Every edge has its own owner, who reports the capacity of its edge
(single-resource domain `ℝ_+`). Coalition worth = maximum source–sink flow through the
coalition's edges.
-/

namespace Withholding.Skel

open Finset

/-! ## Generic flows and cuts on a finite directed multigraph `tl, hd : E → V` -/

section Generic

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- `f` is a feasible `s`–`t` flow for capacities `cap` that uses only edges of `S`. -/
structure IsFlowOn (tl hd : E → V) (s t : V) (cap : E → ℝ) (S : Finset E) (f : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ f e
  le_cap : ∀ e, f e ≤ cap e
  off : ∀ e, e ∉ S → f e = 0
  cons : ∀ v, v ≠ s → v ≠ t →
    ∑ e ∈ univ.filter (fun e => hd e = v), f e = ∑ e ∈ univ.filter (fun e => tl e = v), f e

/-- Net flow out of the source. -/
def flowVal (tl hd : E → V) (s : V) (f : E → ℝ) : ℝ :=
  ∑ e ∈ univ.filter (fun e => tl e = s), f e - ∑ e ∈ univ.filter (fun e => hd e = s), f e

/-- Maximum `s`–`t` flow through the edges of `S`. -/
noncomputable def maxFlow (tl hd : E → V) (s t : V) (cap : E → ℝ) (S : Finset E) : ℝ :=
  sSup {x | ∃ f, IsFlowOn tl hd s t cap S f ∧ flowVal tl hd s f = x}

/-- `b` is reachable from `a` by a directed path that avoids the edges of `C`. -/
def ReachAvoid (tl hd : E → V) (C : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => ∃ e, e ∉ C ∧ tl e = a ∧ hd e = b)

/-- `C` is a source–sink edge cut. -/
def IsCut (tl hd : E → V) (s t : V) (C : Finset E) : Prop := ¬ ReachAvoid tl hd C s t

/-- A *structural cut*: an inclusion-minimal source–sink edge cut. -/
def IsStructuralCut (tl hd : E → V) (s t : V) (C : Finset E) : Prop :=
  IsCut tl hd s t C ∧ ∀ C', C' ⊂ C → ¬ IsCut tl hd s t C'

open Classical in
/-- Number of structural cuts. -/
noncomputable def numCuts (tl hd : E → V) (s t : V) : ℕ :=
  (univ.filter (fun C : Finset E => IsStructuralCut tl hd s t C)).card

end Generic

/-! ## The series network -/

/-- Internal vertices of one module. -/
inductive MV (m R : ℕ)
  | l (σ : Fin R)
  | u (j : Fin m)
  | v (j : Fin m)
  | r (τ : Fin R)
  deriving DecidableEq, Fintype

/-- Edges of one module: `s₀l_σ`, `l_σu_j`, the middle edge `u_jv_j`, `v_jr_τ`, `r_τs₁`. -/
inductive ME (m R : ℕ)
  | sl (σ : Fin R)
  | lu (σ : Fin R) (j : Fin m)
  | uv (j : Fin m)
  | vr (j : Fin m) (τ : Fin R)
  | rs (τ : Fin R)
  deriving DecidableEq, Fintype

/-- Vertices: terminals `s_i` (`inl i`, `i ≤ k`) and the internal vertices of module `i`. -/
abbrev DV (k m R : ℕ) := Fin (k + 1) ⊕ (Fin k × MV m R)

/-- Edges (= owners): `(i, e)` is edge `e` of module `i`. -/
abbrev DE (k m R : ℕ) := Fin k × ME m R

/-- Tail of an edge. -/
def dtl {k m R : ℕ} : DE k m R → DV k m R
  | (i, .sl _) => .inl i.castSucc
  | (i, .lu σ _) => .inr (i, .l σ)
  | (i, .uv j) => .inr (i, .u j)
  | (i, .vr j _) => .inr (i, .v j)
  | (i, .rs τ) => .inr (i, .r τ)

/-- Head of an edge. -/
def dhd {k m R : ℕ} : DE k m R → DV k m R
  | (i, .sl σ) => .inr (i, .l σ)
  | (i, .lu _ j) => .inr (i, .u j)
  | (i, .uv j) => .inr (i, .v j)
  | (i, .vr _ τ) => .inr (i, .r τ)
  | (i, .rs _) => .inl i.succ

/-- Source `s_0`. -/
def dsrc {k m R : ℕ} : DV k m R := .inl 0

/-- Sink `s_k`. -/
def dsnk {k m R : ℕ} : DV k m R := .inl (Fin.last k)

/-- Network worth: maximum flow from `s_0` to `s_k` through the coalition's edges, with the
reports as capacities. -/
noncomputable def dagWorth {k m R : ℕ} (b : DE k m R → ℝ) (S : Finset (DE k m R)) : ℝ :=
  maxFlow dtl dhd dsrc dsnk b S

/-- Middle edges. -/
def isMid {k m R : ℕ} : DE k m R → Prop
  | (_, .uv _) => True
  | _ => False

instance {k m R : ℕ} : DecidablePred (isMid (k := k) (m := m) (R := R)) := fun e => by
  rcases e with ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [isMid] <;> infer_instance

/-- The profile of a configuration `H` (`H i` = high middle edges of module `i`): a middle edge
reports `m` if high and `1` if low; every auxiliary edge reports `m²`. -/
def dagProf {k m R : ℕ} (H : Cfg k m) : DE k m R → ℝ
  | (i, .uv j) => if j ∈ H i then (m : ℝ) else 1
  | _ => (m : ℝ) ^ 2

/-- Payment array of the middle edges at the profile of `H`. -/
def midPay {k m R : ℕ} (y : (DE k m R → ℝ) → DE k m R → ℝ) (H : Cfg k m) :
    Fin k → Fin m → ℝ :=
  fun i j => y (dagProf H) (i, .uv j)

/-- Total payment `Q(H)` of the auxiliary owners at the profile of `H`. -/
def auxPay {k m R : ℕ} (y : (DE k m R → ℝ) → DE k m R → ℝ) (H : Cfg k m) : ℝ :=
  ∑ e ∈ univ.filter (fun e => ¬ isMid e), y (dagProf H) e

/-- Proof device for the coalition flows of Appendix E: route the value `V` through the fans
`σ i`, `τ i` of module `i` and split it over the middle edges `J i` in proportion to their
capacities. -/
noncomputable def propFlow {k m R : ℕ} (b : DE k m R → ℝ) (σ τ : Fin k → Fin R)
    (J : Fin k → Finset (Fin m)) (V : ℝ) : DE k m R → ℝ
  | (i, .sl s) => if s = σ i then V else 0
  | (i, .rs t) => if t = τ i then V else 0
  | (i, .uv j) => if j ∈ J i then b (i, .uv j) * V / ∑ j' ∈ J i, b (i, .uv j') else 0
  | (i, .lu s j) => if s = σ i ∧ j ∈ J i then b (i, .uv j) * V / ∑ j' ∈ J i, b (i, .uv j') else 0
  | (i, .vr j t) => if t = τ i ∧ j ∈ J i then b (i, .uv j) * V / ∑ j' ∈ J i, b (i, .uv j') else 0

/-- The edges of `C` that lie in module `i`, as edges of the one-module network. -/
def modPart {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) : Finset (DE 1 m R) :=
  (C.filter (fun e => e.1 = i)).image (fun e => ((0 : Fin 1), e.2))

end Withholding.Skel
