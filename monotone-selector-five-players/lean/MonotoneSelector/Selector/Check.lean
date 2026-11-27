/-!
# Theorem B: the certificate checker (computable, kernel-reducible; no proofs here)

Everything here is plain `Nat`/`Int`/`List`/`Bool` code with structural recursion, so that
`decide +kernel` can run it. The semantics (what a passing check means for games) is in
`Defs.lean` and the soundness lemmas.

Conventions (as in the note, Section 4.3, and `verify_certs_strict.py`):
* players `0..4`; a coalition is a bit mask `S < 32` (`p ∈ S` iff bit `p` of `S` is set), `N = 31`;
* games `a = 0..4` are `r_0, r_1, q_0, q_1, q_2`;
* a topology is the list of six block masks `[B00, B01, B02, B10, B11, B12]`, block `B_jk` on the
  arc `r_j → q_k` (game `j` to game `2+k`);
* variables of the cone `K_j`: `v^a(U)` has key `vkey a U`, the coordinate `p` of the witness point
  `x^{a,S}` has key `xkey a S p`.
-/

namespace Selector

/-- Sparse linear form over variable keys; `addTerm` keeps it sorted with no zero entries. -/
abbrev Form := List (Nat × Int)

/-- Add `c · (variable k)` to a sorted sparse form. -/
def addTerm (k : Nat) (c : Int) : Form → Form
  | [] => bif c == 0 then [] else [(k, c)]
  | (k', c') :: t =>
    bif Nat.blt k k' then (bif c == 0 then (k', c') :: t else (k, c) :: (k', c') :: t)
    else bif Nat.beq k k' then (bif c + c' == 0 then t else (k, c + c') :: t)
    else (k', c') :: addTerm k c t

/-- `addForm m f acc = acc + m · f`. -/
def addForm (m : Int) : Form → Form → Form
  | [], acc => acc
  | (k, c) :: f, acc => addForm m f (addTerm k (m * c) acc)

/-- Key of coordinate `p` of the witness point `x^{a,S}` (keys `< 800`). -/
def xkey (a S p : Nat) : Nat := (a * 32 + S) * 5 + p

/-- Key of the worth variable `v^a(U)` (keys `≥ 800`). -/
def vkey (a U : Nat) : Nat := 800 + a * 32 + U

/-- Bit `p` of the mask `m`. -/
def bit (m p : Nat) : Bool := Nat.testBit m p

/-- `c · x^{a,S}(U)` as a sparse form (unsorted). -/
def xsum (a S U : Nat) (c : Int) : Form :=
  ((List.range 5).filter (bit U)).map (fun p => (xkey a S p, c))

/-- Block mask `B_sk` from the six-mask list. -/
def blk (B : List Nat) (s k : Nat) : Nat := B.getD (3 * s + k) 0

/-- `U ⊇ B` for masks. -/
def supMask (U Bm : Nat) : Bool := Nat.beq (U &&& Bm) Bm

/-- The row of the cone `K_j` with label code
`code = kind + 8 * (f1 + 8 * (f2 + 32 * f3))`, or `none` if the label is out of range.
`some (true, f)` is an inequality row `f ≤ 0`, `some (false, f)` an equation `f = 0`.
* kind 0, `E1 a S`: `x^{a,S}(N) - v^a(N) = 0`;
* kind 1, `E2 a S`: `x^{a,S}(S) - v^a(S) = 0`;
* kind 2, `W a S U`: `v^a(U) - x^{a,S}(U) ≤ 0`;
* kind 3, `P1 s k U` (`U ⊇ B_sk`): `v^s(U) - v^{2+k}(U) ≤ 0`;
* kind 4, `P2 s k U` (`U ⊉ B_sk`): `v^{2+k}(U) - v^s(U) = 0`;
* kind 5, `G j`: `v^j(N) - v^{1-j}(N) ≤ 0` (only for the `j` of the case). -/
def rowOf (B : List Nat) (j code : Nat) : Option (Bool × Form) :=
  let kind := code % 8
  let f1 := code / 8 % 8
  let f2 := code / 64 % 32
  let f3 := code / 2048
  match kind with
  | 0 => bif Nat.blt f1 5 then some (false, (vkey f1 31, -1) :: xsum f1 f2 31 1) else none
  | 1 => bif Nat.blt f1 5 then some (false, (vkey f1 f2, -1) :: xsum f1 f2 f2 1) else none
  | 2 => bif Nat.blt f1 5 && Nat.blt f3 32 then
           some (true, (vkey f1 f3, 1) :: xsum f1 f2 f3 (-1)) else none
  | 3 => bif Nat.blt f1 2 && Nat.blt f2 3 && Nat.blt f3 32 && supMask f3 (blk B f1 f2) then
           some (true, [(vkey f1 f3, 1), (vkey (2 + f2) f3, -1)]) else none
  | 4 => bif Nat.blt f1 2 && Nat.blt f2 3 && Nat.blt f3 32 && !supMask f3 (blk B f1 f2) then
           some (false, [(vkey (2 + f2) f3, 1), (vkey f1 f3, -1)]) else none
  | 5 => bif Nat.beq f1 j && Nat.blt j 2 then
           some (true, [(vkey j 31, 1), (vkey (1 - j) 31, -1)]) else none
  | _ => none

/-- Accumulate `Σ_r c_r · row_r`; `none` if a label is invalid or an inequality row has
a negative multiplier. -/
def rowsAcc (B : List Nat) (j : Nat) : List (Nat × Int) → Form → Option Form
  | [], acc => some acc
  | (code, c) :: es, acc =>
    match rowOf B j code with
    | none => none
    | some (ineq, f) => bif ineq && decide (c < 0) then none else rowsAcc B j es (addForm c f acc)

/-- `D · ε_{λ,a}` as a sparse form: `lam` lists the support of the vertex as
`(S, num, den)` (weight `num/den`), `ch` the chosen game for each support coalition, and
`g = G_j = v^j(N)`:
`ε = Σ_S λ_S [v^{a(S)}(S) - (v^{a(S)}(N) - v^j(N)) [i* ∈ S]] - v^j(N)`. -/
def epsForm (istar j D : Nat) : List (Nat × Nat × Nat) → List Nat → Form
  | (S, num, den) :: lam, a :: ch =>
      let w : Int := ((D * num / den : Nat) : Int)
      (vkey a S, w) :: (bif bit S istar then (vkey a 31, -w) :: (vkey j 31, w) :: epsForm istar j D lam ch
        else epsForm istar j D lam ch)
  | _, _ => [(vkey j 31, -(D : Int))]

/-- Zig-zag decoding of a signed multiplier. -/
def unzig (z : Nat) : Int := bif z % 2 == 0 then ((z / 2 : Nat) : Int) else -((z / 2 : Nat) : Int)

/-- An entry `e = code + 65536 * z`: row code and zig-zag multiplier. -/
def decodeEntry (e : Nat) : Nat × Int := (e % 65536, unzig (e / 65536))

/-- A certificate `D :: entries`: scale `D`, then entries `(row code, D · y_r)`. It is valid for
the case `(lam, ch)` if `D > 0`, every `D · λ_S` is an integer, every row label is valid, every
inequality multiplier is `≥ 0`, and `Σ_r (D y_r) row_r - D ε_{λ,a} = 0` identically. -/
def certOK (B : List Nat) (istar j : Nat) (lam : List (Nat × Nat × Nat)) (ch : List Nat) :
    List Nat → Bool
  | [] => false
  | D :: es =>
    Nat.blt 0 D && lam.all (fun e => Nat.blt 0 e.2.2 && Nat.beq (D * e.2.1 % e.2.2) 0) &&
      match rowsAcc B j (es.map decodeEntry) [] with
      | none => false
      | some acc => (addForm (-1) (epsForm istar j D lam ch) acc).isEmpty

/-! ## Domination and the required cases -/

/-- One implied inequality `v^a(S) ≤ v^b(S)` from (P1)/(P2) on an arc: source `a` to sink `b`
always; sink `b = 2+k` to source `a` when `S ⊉ B_ak` (then (P2) gives equality). -/
def base (B : List Nat) (S a b : Nat) : Bool :=
  (Nat.blt a 2 && Nat.ble 2 b && Nat.blt b 5) ||
  (Nat.ble 2 a && Nat.blt a 5 && Nat.blt b 2 && !supMask S (blk B b (a - 2)))

/-- Reachability along `base` in at most `n` steps (transitive closure). -/
def reach (B : List Nat) (S : Nat) : Nat → Nat → Nat → Bool
  | 0, a, b => Nat.beq a b
  | n + 1, a, b => Nat.beq a b || (List.range 5).any (fun m => base B S a m && reach B S n m b)

/-- `G_a ≥ G_b` is implied: `a = b`; `a` a sink and `b` a source ((P1) at `N`); or
`a = 1-j`, `b = j` (the case assumption `G_j ≤ G_{1-j}`). -/
def gge (j a b : Nat) : Bool :=
  Nat.beq a b || (Nat.ble 2 a && Nat.blt a 5 && Nat.blt b 2) || (Nat.beq a (1 - j) && Nat.beq b j)

/-- `a` is dominated by `b` at `S`: `τ_a(S) ≤ τ_b(S)` on every family of the case. -/
def dom (B : List Nat) (istar j S a b : Nat) : Bool :=
  reach B S 4 a b && (!bit S istar || gge j a b)

/-- Strict domination with ties broken by index (the relation used by the verifier). -/
def beats (B : List Nat) (istar j S a b : Nat) : Bool :=
  !Nat.beq b a && dom B istar j S a b && (!dom B istar j S b a || Nat.blt b a)

/-- Undominated games at `S`. -/
def undom (B : List Nat) (istar j S : Nat) : List Nat :=
  (List.range 5).filter (fun a => !(List.range 5).any (beats B istar j S a))

/-- The table of undominated games, `S = 0..31`. -/
def undomTable (B : List Nat) (istar j : Nat) : List (List Nat) :=
  (List.range 32).map (undom B istar j)

/-- One step up the domination order (or stay). -/
def stepUp (B : List Nat) (istar j S a : Nat) : Nat :=
  ((List.range 5).find? (beats B istar j S a)).getD a

/-- Five steps up: an undominated dominator of `a` (checked by `topOK`). -/
def top (B : List Nat) (istar j S a : Nat) : Nat :=
  stepUp B istar j S (stepUp B istar j S (stepUp B istar j S (stepUp B istar j S
    (stepUp B istar j S a))))

/-- Every `top` value is in the undominated table. -/
def topOK (B : List Nat) (istar j : Nat) (tbl : List (List Nat)) : Bool :=
  (List.range 32).all (fun S => (List.range 5).all (fun a => (tbl.getD S []).contains (top B istar j S a)))

/-- Cartesian product, first list slowest (as `itertools.product`). -/
def prodLists : List (List Nat) → List (List Nat)
  | [] => [[]]
  | l :: ls => l.flatMap (fun a => (prodLists ls).map (a :: ·))

/-- A choice list uses at least two different games. -/
def multi (ch : List Nat) : Bool := ch.any (fun a => !Nat.beq a (ch.headD 0))

/-- The required cases at a vertex: undominated choices using at least two games. -/
def reqChoices (tbl : List (List Nat)) (lam : List (Nat × Nat × Nat)) : List (List Nat) :=
  (prodLists (lam.map (fun e => tbl.getD e.1 []))).filter multi

/-- Check the required cases of one vertex against a prefix of the certificate list. -/
def checkCases (B : List Nat) (istar j : Nat) (lam : List (Nat × Nat × Nat)) :
    List (List Nat) → List (List Nat) → Option (List (List Nat))
  | [], cs => some cs
  | _ :: _, [] => none
  | ch :: chs, c :: cs => bif certOK B istar j lam ch c then checkCases B istar j lam chs cs else none

/-- Walk the vertices in order, consuming the certificates in order; all must be used. -/
def checkVerts (B : List Nat) (istar j : Nat) (tbl : List (List Nat)) :
    List (List (Nat × Nat × Nat)) → List (List Nat) → Bool
  | [], cs => cs.isEmpty
  | lam :: vs, cs =>
    match checkCases B istar j lam (reqChoices tbl lam) cs with
    | none => false
    | some rest => checkVerts B istar j tbl vs rest

/-- The check for the vertices with indices `lo ≤ t < hi` of `verts`, at `(B, i*, j)`: the
parameters are in range (six block masks below `32`, `i* < 5`, `j < 2`), every `top` value is
undominated, and the certificates cover the required cases of those vertices, in order. -/
def checkRange (verts : List (List (Nat × Nat × Nat))) (B : List Nat) (istar j lo hi : Nat)
    (certs : List (List Nat)) : Bool :=
  let tbl := undomTable B istar j
  Nat.beq B.length 6 && B.all (fun m => Nat.blt m 32) && Nat.blt istar 5 && Nat.blt j 2 &&
    topOK B istar j tbl && checkVerts B istar j tbl ((verts.drop lo).take (hi - lo)) certs

/-! ## The vertex data lie in `Λ` -/

/-- Sum of fractions `num / den` as an unreduced pair. -/
def fracSum : List (Nat × Nat) → Nat × Nat
  | [] => (0, 1)
  | (a, b) :: l => let r := fracSum l; (a * r.2 + r.1 * b, b * r.2)

/-- A vertex entry list is a balanced weight vector: masks `1 ≤ S ≤ 30`, weights `num/den > 0`,
and for every player `p < 5` the weights of the coalitions containing `p` sum to `1`. -/
def vertexOK (lam : List (Nat × Nat × Nat)) : Bool :=
  lam.all (fun e => Nat.ble 1 e.1 && Nat.ble e.1 30 && Nat.blt 0 e.2.1 && Nat.blt 0 e.2.2) &&
  (List.range 5).all (fun p =>
    let r := fracSum ((lam.filter (fun e => bit e.1 p)).map (fun e => e.2))
    Nat.beq r.1 r.2)

end Selector
