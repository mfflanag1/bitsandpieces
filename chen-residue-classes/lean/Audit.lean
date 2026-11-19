import PrimitiveGcd

set_option pp.fullNames true
set_option pp.funBinderTypes true

open PrimitiveGcd

/-! ## Headline statements -/
#print PrimitiveGcd.oddSupp
#print PrimitiveGcd.oddPart
#print PrimitiveGcd.D
#check @PrimitiveGcd.mem_oddSupp
#check @PrimitiveGcd.D_dvd_pow_sub_one_of_coprime
#check @PrimitiveGcd.coprime_D_of_prime
#check @PrimitiveGcd.D_dvd_pow_sub_one
#check @PrimitiveGcd.D_dvd_gcd
#check @PrimitiveGcd.D_two
#check @PrimitiveGcd.D_four
#check @PrimitiveGcd.D_six
#check @PrimitiveGcd.padicValNat_D
#check @PrimitiveGcd.exists_unit_pow_ne_one

/-! ## Axioms -/
#print axioms PrimitiveGcd.mem_oddSupp
#print axioms PrimitiveGcd.D_dvd_pow_sub_one_of_coprime
#print axioms PrimitiveGcd.coprime_D_of_prime
#print axioms PrimitiveGcd.D_dvd_pow_sub_one
#print axioms PrimitiveGcd.D_dvd_gcd
#print axioms PrimitiveGcd.D_two
#print axioms PrimitiveGcd.D_four
#print axioms PrimitiveGcd.D_six
#print axioms PrimitiveGcd.padicValNat_D
#print axioms PrimitiveGcd.exists_unit_pow_ne_one

/-! ## NUMERICAL CHECK (evaluation only, not a proof)
For k ∈ {2,4,6}: over all pairs of primes k+1 < u < v < 200, report
(k, D k, number of pairs, every gcd(u^k-1, v^k-1) divisible by D k, minimum gcd). -/
def checkPrimes (k : ℕ) : List ℕ :=
  (List.range 200).filter fun u => decide (k + 1 < u) && decide u.Prime

def checkGcds (k : ℕ) : List ℕ :=
  (checkPrimes k).flatMap fun u => (checkPrimes k).filterMap fun v =>
    if u < v then some (Nat.gcd (u ^ k - 1) (v ^ k - 1)) else none

#eval [2, 4, 6].map fun k =>
  let gs := checkGcds k
  (k, D k, gs.length, gs.all (fun g => g % D k == 0), gs.foldl min (gs.headD 0),
    gs.foldl min (gs.headD 0) == D k)
