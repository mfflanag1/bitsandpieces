import GoldbachFormal

/-! Statement audit for the semiprime Fermat pseudoprime bound.
Run from an extraction root with `lake env lean <this file>`.
Nothing here modifies or re-states the candidate's definitions. -/

set_option pp.fullNames true

/-! ## 1. Definitions the headline statements unfold to -/
#print SemiprimeFermat.exceptional
#print Nat.FermatPsp
#print Nat.ProbablePrime
#print Nat.Prime
#check @Nat.clog
#check @Nat.sqrt
#check @Nat.choose
#check @Real.log
#check @Asymptotics.IsBigO
#check @Asymptotics.isBigO_iff

/-! Conventions of the natural-number functions that appear in the bounds. -/
#eval (List.range 18).map fun B => (B, Nat.clog 2 B)
#eval (List.range 18).map fun X => (X, Nat.sqrt X)
#check @Nat.clog_le_iff_le_pow
#check @Real.natCeil_logb_natCast
#check @Nat.sqrt_le'
#check @Nat.lt_succ_sqrt'

/-! ## 2. Headline statements -/
#check SemiprimeFermat.exceptional
#check SemiprimeFermat.exceptional_card_le
#check SemiprimeFermat.exceptional_card_fixed
#check SemiprimeFermat.exceptional_card_uniform
#check SemiprimeFermat.exceptional_isBigO_fixed
#check SemiprimeFermat.exceptional_isBigO_varying

/-! ## 3. The same statements with numeral types and coercions shown -/
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#check SemiprimeFermat.exceptional_card_le
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#check SemiprimeFermat.exceptional_card_fixed
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#check SemiprimeFermat.exceptional_card_uniform
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#check SemiprimeFermat.exceptional_isBigO_fixed
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#check SemiprimeFermat.exceptional_isBigO_varying

/-! ## 4. Axioms -/
#print axioms SemiprimeFermat.exceptional_card_le
#print axioms SemiprimeFermat.exceptional_card_fixed
#print axioms SemiprimeFermat.exceptional_card_uniform
#print axioms SemiprimeFermat.exceptional_isBigO_fixed
#print axioms SemiprimeFermat.exceptional_isBigO_varying

/-! ## 5. Environment scan of the five modules: every constant they add, by kind;
and whether the short names exist at root level (shadowing check). -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := [`GoldbachFormal.SemiprimeFermat.Finite, `GoldbachFormal.SemiprimeFermat.Grid,
    `GoldbachFormal.SemiprimeFermat.Bound, `GoldbachFormal.SemiprimeFermat.Optimization,
    `GoldbachFormal.SemiprimeFermat.Main]
  let idxs ← mods.mapM fun m => do
    let some i := env.getModuleIdx? m | throwError "module {m} not found"
    pure i
  let consts := env.constants.fold (init := (#[] : Array (Name × ConstantInfo)))
    fun acc n ci => match env.getModuleIdxFor? n with
      | some i => if idxs.contains i then acc.push (n, ci) else acc
      | none => acc
  let kind : ConstantInfo → String
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  let count (k : String) := (consts.filter fun (_, ci) => kind ci == k).size
  logInfo m!"constants added by the five SemiprimeFermat modules: {consts.size}"
  for k in ["axiom", "opaque", "def", "theorem", "inductive", "constructor", "recursor", "quot"] do
    logInfo m!"  kind {k}: {count k}"
  logInfo m!"  unsafe constants: {(consts.filter fun (_, ci) => ci.isUnsafe).size}"
  logInfo m!"  partial constants: {(consts.filter fun (_, ci) => ci.isPartial).size}"
  let visible : Array String := (consts.filter fun (n, _) => !n.isInternalDetail).map
    (fun (n, ci) => s!"{kind ci} {n}")
  for s in visible.qsort (fun a b => decide (a < b)) do
    logInfo m!"  {s}"
  for n in [`exceptional, `exceptional_card_le, `exceptional_card_fixed,
      `exceptional_card_uniform, `exceptional_isBigO_fixed, `exceptional_isBigO_varying] do
    logInfo m!"root-level name {n} exists: {env.contains n}"

/-! ## 6. Reviewer checks. New `theorem`s and `example`s proved here; they use the
candidate's declarations unchanged. -/
namespace ReviewAudit13
open SemiprimeFermat

/-- For every base `B ≥ 1`, membership in `exceptional B X` is exactly:
`n ≤ X`, `n` is a product of two primes (equal allowed), and `B^(n-1) ≡ 1 (mod n)`.
The lower bound `1 ≤ n`, compositeness and `1 < n` in Mathlib's predicate are automatic. -/
theorem mem_exceptional_iff (B X n : ℕ) (hB : 1 ≤ B) :
    n ∈ exceptional B X ↔
      n ≤ X ∧ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∧ B ^ (n - 1) ≡ 1 [MOD n] := by
  classical
  unfold exceptional
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hX⟩, hpsp, hpq⟩
    exact ⟨hX, hpq, (Nat.probablePrime_iff_modEq n hB).1 hpsp.1⟩
  · rintro ⟨hX, ⟨p, q, hp, hq, rfl⟩, hmod⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have h1 : 1 < p * q := by nlinarith
    exact ⟨⟨by omega, hX⟩, ⟨(Nat.probablePrime_iff_modEq _ hB).2 hmod,
      Nat.not_prime_mul (by omega) (by omega), h1⟩, p, q, hp, hq, rfl⟩

#print axioms ReviewAudit13.mem_exceptional_iff

/-- A prime square is counted: 4 = 2·2 passes at base 5. -/
example : 4 ∈ exceptional 5 4 :=
  (mem_exceptional_iff 5 4 4 (by norm_num)).2
    ⟨le_rfl, ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩, by decide⟩

/-- An even semiprime is counted: 6 = 2·3 passes at base 7. -/
example : 6 ∈ exceptional 7 6 :=
  (mem_exceptional_iff 7 6 6 (by norm_num)).2
    ⟨le_rfl, ⟨2, 3, Nat.prime_two, Nat.prime_three, rfl⟩, by decide⟩

set_option exponentiation.threshold 400 in
/-- The classical example 341 = 11·31 at base 2. -/
example : 341 ∈ exceptional 2 341 :=
  (mem_exceptional_iff 2 341 341 (by norm_num)).2
    ⟨le_rfl, ⟨11, 31, by norm_num, by norm_num, rfl⟩, by decide⟩

/-- A semiprime that fails the test is not counted: 15 at base 2. -/
example : 15 ∉ exceptional 2 15 := fun h =>
  absurd ((mem_exceptional_iff 2 15 15 (by norm_num)).1 h).2.2 (by decide)

/-- A base larger than the modulus is allowed by the definition (9 at base 8 is in
`exceptional 8 9`); the uniform theorem restricts to `B ≤ X`, the finite one does not. -/
example : 9 ∈ exceptional 8 9 :=
  (mem_exceptional_iff 8 9 9 (by norm_num)).2
    ⟨le_rfl, ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩, by decide⟩

/-- Base 1 is degenerate (every semiprime passes), which is why `2 ≤ B` is assumed. -/
example : 15 ∈ exceptional 1 15 :=
  (mem_exceptional_iff 1 15 15 le_rfl).2
    ⟨le_rfl, ⟨3, 5, Nat.prime_three, Nat.prime_five, rfl⟩, by decide⟩

/-- Base 0 is junk: `0^(n-1) - 1` is truncated to 0 in ℕ, so every composite passes. -/
example : 15 ∈ exceptional 0 15 := by
  classical
  unfold exceptional
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by norm_num, le_rfl⟩, ?_, 3, 5, Nat.prime_three, Nat.prime_five, rfl⟩
  unfold Nat.FermatPsp Nat.ProbablePrime
  norm_num

/-- `L = Nat.clog 2 B` is the ceiling of the real base-two logarithm. -/
example (B : ℕ) : ⌈Real.logb 2 B⌉₊ = Nat.clog 2 B := by
  simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 B

/-- The finite estimate needs neither `4 ≤ X` nor `B ≤ X`; it is stated for all `X`. -/
example (B G : ℕ) (hB : 2 ≤ B) (hG : 0 < G) :
    ((exceptional B 0).card : ℝ) ≤ (Nat.sqrt 0 : ℝ) +
      ((∑ g ∈ Finset.Icc 1 G, (g * Nat.clog 2 B).choose 2 : ℕ) : ℝ) +
      ((0 : ℕ) : ℝ) * (1 + Real.log ((0 : ℕ) : ℝ)) / G :=
  exceptional_card_le 0 B G hB hG

end ReviewAudit13
