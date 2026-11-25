import GoldbachFormal.Dyadic.SeedCounts
import Mathlib.NumberTheory.Pell

/-! An integral Pell unit and the odd-power branch of the dyadic seed construction. -/
namespace DyadicSign
namespace PellConstruction

private theorem disc_nonsquare {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ¬IsSquare (((2*(p-4):ℕ):ℤ)^2 * ((p*(p-8):ℕ):ℤ)) := by
  rintro ⟨z,hz⟩
  have eq := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at eq
  have hpd : p ∣ z.natAbs*z.natAbs := by rw [← eq]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  obtain ⟨t,ht⟩ := (hp.dvd_mul.mp hpd).elim id id
  rw [ht] at eq
  have cut : (2*(p-4))^2*(p-8) = p*(t*t) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination (norm := ring_nf) eq
  have d : p ∣ (2*(p-4))^2*(p-8) := ⟨_,cut⟩
  rcases hp.dvd_mul.mp d with h|h
  · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    · have := Nat.le_of_dvd (by omega : 0 < p-4) h; omega
  · have := Nat.le_of_dvd (by omega : 0 < p-8) h; omega

/-- Passing to the discriminant (2u)²D produces a Pell unit whose radical
coefficient is a multiple of 2u, without computing a unit order modulo u. -/
theorem exists_step {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ∃ e f : ℤ, 1 < e ∧ 0 < f ∧ ((2*(p-4):ℕ):ℤ) ∣ f ∧
      e^2 - ((p*(p-8):ℕ):ℤ)*f^2 = 1 := by
  have u0 : 0 < p-4 := by omega
  have s0 : 0 < p-8 := by omega
  obtain ⟨a,ha,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by positivity) (disc_nonsquare hp big)
  refine ⟨a.x, ((2*(p-4):ℕ):ℤ)*a.y, ha, mul_pos (by positivity) hy, ⟨_,rfl⟩,?_⟩
  linear_combination a.prop

/-- Both real embeddings of the integer Lucas coefficients. -/
theorem luc_embeddings (u : ℤ) {A B R : ℝ} (sum : A+B = u) (prod : A*B=4)
    (diff : A-B=R) (n : ℕ) :
    (lucC u 4 n : ℝ) = A^n+B^n ∧ (lucL u 4 n : ℝ)*R = A^n-B^n := by
  have ar : A^2 = u*A-4 := by nlinarith [sum,congrArg (A * ·) sum]
  have br : B^2 = u*B-4 := by nlinarith [sum,congrArg (B * ·) sum]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucC,lucL]
  | one => norm_num [lucC,lucL,sum,diff]
  | more n ih jh =>
    simp only [lucC,lucL,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    constructor
    · rw [jh.1,ih.1]
      linear_combination -(A^n)*ar -(B^n)*br
    · linear_combination (u:ℝ)*jh.2 - 4*ih.2 -(A^n)*ar +(B^n)*br

private theorem odd_trace_dvd (u : ℤ) {m : ℕ} (hm : Odd m) : u ∣ lucC u 4 m := by
  obtain ⟨k,rfl⟩ := hm
  induction k with
  | zero => simp [lucC]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,lucC]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right ih _)

private theorem parameters {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ∃ b d : ℕ, 0 < d ∧ d < b ∧ (b-d)%4=2 ∧ d ∣ p-8 ∧
      ∀ V : ℕ, p-4 ∣ V → b ∣ V*V := by
  by_cases h3 : 3 ∣ p-4
  · exact ⟨3,1,by decide,by decide,by decide,one_dvd _,fun V h => dvd_mul_of_dvd_left (h3.trans h) _⟩
  · have nd := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr (by omega)
    have sd : 3 ∣ p-8 := by omega
    have odd := hp.odd_of_ne_two (by omega)
    have := Nat.odd_iff.mp odd
    have uodd : (p-4)%4=1 ∨ (p-4)%4=3 := by omega
    have sqmod : ((p-4)*(p-4))%4=1 := by rw [Nat.mul_mod]; rcases uodd with h|h <;> rw [h]
    have bound : 3 < (p-4)*(p-4) := by nlinarith [show 7 ≤ p-4 by omega]
    exact ⟨(p-4)*(p-4),3,by decide,bound,by omega,sd,fun _ h => Nat.mul_dvd_mul h h⟩

private def embed {D : ℤ} (R : ℝ) (square : R^2=D) : Pell.Solution₁ D →* ℝ where
  toFun a := a.x + a.y * R
  map_one' := by simp
  map_mul' a b := by
    simp only [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,Int.cast_add,Int.cast_mul]
    linear_combination -(a.y:ℝ)*b.y*square

private theorem embed_zpow {D : ℤ} {R : ℝ} (sq : R^2 = D) (a : Pell.Solution₁ D) (j : ℤ) :
    ((a^j).x:ℝ) + (a^j).y*R = ((a.x:ℝ)+a.y*R)^j := by
  apply map_zpow' (embed R sq) _ a j
  intro b
  change ((b⁻¹.x:ℝ) + b⁻¹.y*R) = ((b.x:ℝ)+b.y*R)⁻¹
  simp only [Pell.Solution₁.x_inv,Pell.Solution₁.y_inv,Int.cast_neg]
  apply eq_inv_of_mul_eq_one_left
  have prop : (b.x:ℝ)^2 - D*(b.y:ℝ)^2 = 1 := by exact_mod_cast b.prop
  linear_combination prop - (b.y:ℝ)^2*sq

/-- A balanced norm orbit. The two displayed real equalities keep both
embeddings and all powers of two explicit. -/
structure Orbit (u D : ℤ) (R T L : ℝ) : Prop where
  coords : ∀ (m : ℕ), 0 < m → ∀ j : ℤ, ∃ V U : ℤ, Odd V ∧ Odd U ∧
    (Odd m → u ∣ V) ∧
    (V:ℝ) + U*R = 2*2^m*Real.exp ((m:ℝ)*L + j*T) ∧
    (V:ℝ) - U*R = 2*2^m*Real.exp (-((m:ℝ)*L + j*T)) ∧
    V^2-D*U^2=4*4^m

private theorem exp_linear (a e : ℝ) (ha : 0 < a) (he : 0 < e) (m : ℕ) (j : ℤ) :
    Real.exp ((m:ℝ)*Real.log a + j*Real.log e) = a^m*e^j := by
  rw [← Real.log_pow, ← Real.log_zpow, Real.exp_add,Real.exp_log (pow_pos ha _),Real.exp_log (zpow_pos he _)]

private theorem make_orbit {u D : ℤ} {R A B : ℝ} (sq : R^2=D) (sum : A+B=u) (prod : A*B=4)
    (dif : A-B=R) (apos : 0<A) (odd : Odd u) (a : Pell.Solution₁ ((2*u)^2*D))
    (epos : 0 < (a.x:ℝ)+a.y*(2*u*R)) :
    Orbit u D R (Real.log ((a.x:ℝ)+a.y*(2*u*R))) (Real.log (A/2)) := by
  constructor
  intro m hm j
  let C := lucC u 4 m
  let S := lucL u 4 m
  let x := (a^j).x
  let y := 2*u*(a^j).y
  let V := C*x+D*S*y
  let U := S*x+C*y
  have norm : x^2-D*y^2=1 := by dsimp [x,y]; linear_combination (a^j).prop
  have ey : Even y := ⟨u*(a^j).y,by dsimp [y]; ring⟩
  have ox : Odd x := by
    have nem : ¬ Even (x^2) := by
      rw [show x^2=1+D*y^2 by linarith]
      exact Int.not_even_iff_odd.mpr (odd_one.add_even ((ey.pow_of_ne_zero (by decide : (2:ℕ)≠0)).mul_left D))
    exact Int.not_even_iff_odd.mp (fun ex => nem (ex.pow_of_ne_zero (by decide)))
  have oc : Odd C ∧ Odd S := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨(luc_odd u 4 odd (by decide) t).1.1,(luc_odd u 4 odd (by decide) t).2.1⟩
  have E := luc_embeddings u sum prod dif m
  have sr : (2*(u:ℝ)*R)^2 = (((2*u)^2*D:ℤ):ℝ) := by push_cast; linear_combination (2*(u:ℝ))^2*sq
  let e := (a.x:ℝ)+a.y*(2*u*R)
  have ep := embed_zpow sr a j
  have step : (x:ℝ)+y*R = e^j := by simpa [x,y,e,mul_assoc,mul_left_comm,mul_comm] using ep
  have step' : (x:ℝ)-y*R = (e^j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← step]
    have normR : (x:ℝ)^2-D*(y:ℝ)^2=1 := by exact_mod_cast norm
    linear_combination normR - (y:ℝ)^2*sq
  have aa : (C:ℝ)+(S:ℝ)*R = 2*A^m := by dsimp [C,S]; linarith [E.1,E.2]
  have bb : (C:ℝ)-(S:ℝ)*R = 2*B^m := by dsimp [C,S]; linarith [E.1,E.2]
  have hpos : 0 < A/2 := by positivity
  have plus : (V:ℝ)+(U:ℝ)*R = (2*A^m)*(e^j) := by
    rw [← aa,← step]; dsimp only [V,U]; push_cast
    linear_combination -(S:ℝ)*y*sq
  have minus : (V:ℝ)-(U:ℝ)*R = (2*B^m)*(e^j)⁻¹ := by
    rw [← bb,← step']; dsimp only [V,U]; push_cast
    linear_combination -(S:ℝ)*y*sq
  refine ⟨V,U,(oc.1.mul ox).add_even (ey.mul_left _),(oc.2.mul ox).add_even (ey.mul_left _),
    fun om => dvd_add (dvd_mul_of_dvd_left (odd_trace_dvd u om) _) (dvd_mul_of_dvd_right
      (show u ∣ y from ⟨2*(a^j).y,by dsimp [y]; ring⟩) _),?_,?_,?_⟩
  · rw [plus,exp_linear _ _ hpos epos,div_pow]
    dsimp only [e]
    field_simp
  · rw [minus, Real.exp_neg,exp_linear _ _ hpos epos,div_pow]
    have Bval : B=4/A := (eq_div_iff apos.ne').mpr (by linarith [mul_comm A B])
    rw [Bval,div_pow]
    dsimp only [e]
    rw [show (4:ℝ)^m=2^m*2^m by rw [←mul_pow]; norm_num]
    field_simp
  · have h := congrArg₂ (· * ·) plus minus
    have nzero : e^j ≠ 0 := (zpow_pos epos j).ne'
    have hab : A^m*B^m=4^m := by rw [← mul_pow,prod]
    have hright : (2*A^m*e^j)*(2*B^m*(e^j)⁻¹)=4*4^m := by
      rw [← hab]; field_simp; ring
    have out : (V:ℝ)^2-(D:ℝ)*(U:ℝ)^2=4*4^m := by
      linear_combination h + hright + (U:ℝ)^2*sq
    exact_mod_cast out

private theorem orbit_irrational {u D : ℤ} {R T L : ℝ} (orb : Orbit u D R T L)
    (hr : 0<R) (ht : 0<T) : Irrational (L/(2*T)) := by
  rintro ⟨q,eq⟩
  have hd := q.den_pos
  have eq' := eq
  rw [Rat.cast_def] at eq'
  have de : (q.den:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have te : (2*T) ≠ 0 := by positivity
  have crossed := (div_eq_div_iff de te).mp eq'
  obtain ⟨V,U,_,odd,_,ev,ev',_⟩ := orb.coords q.den hd (-2*q.num)
  have zero : (q.den:ℝ)*L + ((-2*q.num:ℤ):ℝ)*T=0 := by push_cast; linarith
  rw [zero,Real.exp_zero] at ev
  rw [zero,neg_zero,Real.exp_zero] at ev'
  have hu : (U:ℝ)*R=0 := by linarith
  have ui : U=0 := by exact_mod_cast (mul_eq_zero.mp hu).resolve_right hr.ne'
  rw [ui] at odd; exact (by decide : ¬Odd (0:ℤ)) odd

private theorem window (b d : ℕ) (hd : 0<d) : ∃ δ : ℝ, 0<δ ∧ ∀ x : ℝ, |x|<δ →
    b*(Real.exp x-Real.exp (-x))^2 < d*(Real.exp x+Real.exp (-x))^2 := by
  let F := fun x : ℝ => (d:ℝ)*(Real.exp x+Real.exp (-x))^2 - b*(Real.exp x-Real.exp (-x))^2
  have cont : Continuous F := by dsimp [F]; fun_prop
  have atzero : 0 < F 0 := by simp [F]; positivity
  have near := cont.continuousAt.eventually (lt_mem_nhds atzero)
  obtain ⟨δ,hδ,all⟩ := Metric.eventually_nhds_iff.mp near
  exact ⟨δ,hδ,fun x hx => sub_pos.mp (all (by simpa [Real.dist_eq] using hx : dist x 0 < δ))⟩

/-- Integer witness data also give a reflection identity at composite indices. -/
def SplitWitness (p ℓ : ℕ) : Prop := ∃ b d U V : ℕ,
  d < b ∧ (b-d)%4=2 ∧ d ∣ p-8 ∧ b ∣ V*V ∧ Odd V ∧
  V*V = p*(p-8)*(U*U) + 2*2^(ℓ+2) ∧ b*(p*(p-8)*(U*U)) < d*(V*V)

def ArcIndex (θ δ : ℝ) (ℓ : ℕ) : Prop :=
  ℓ%4=1 ∧ ∃ j : ℤ, |((ℓ:ℝ)+1)*θ+j| < δ

/-- A prime in the selected residue class with its rotation within δ of an integer. -/
def ArcPrime (θ δ : ℝ) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ArcIndex θ δ ℓ

private theorem seed_from_orbit {p b d : ℕ} {R L T : ℝ}
    (Tpos : 0<T)
    (sq : R^2=((p*(p-8):ℕ):ℝ)) (orb : Orbit ((p-4:ℕ):ℤ) ((p*(p-8):ℕ):ℤ) R T L)
    (hd : 0<d) (hdb : d<b) (hmod : (b-d)%4=2) (hds : d ∣ p-8)
    (divs : ∀ V : ℕ, p-4 ∣ V → b ∣ V*V) :
    ∃ δ : ℝ, 0<δ ∧ ∀ ℓ, ArcIndex (L/(2*T)) δ ℓ → SplitWitness p ℓ := by
  obtain ⟨w,hw,win⟩ := window b d hd
  refine ⟨w/T,div_pos hw Tpos,?_⟩
  rintro ℓ ⟨mod4,j,near⟩
  let m := (ℓ+1)/2
  have me : 2*m=ℓ+1 := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have mreal : (2:ℝ)*m=(ℓ:ℝ)+1 := by exact_mod_cast me
  obtain ⟨V,U,odd,_,div,plus,minus,norm⟩ := orb.coords m mo.pos j
  let x := (m:ℝ)*L+j*T
  have eq : x=(((ℓ:ℝ)+1)*(L/(2*T))+j)*T := by
    dsimp [x]; rw [← mreal]; field_simp
  have close : |x| < w := by rw [eq,abs_mul,abs_of_pos Tpos]; exact (lt_div_iff₀ Tpos).mp near
  have inequality := mul_lt_mul_of_pos_left (win x close) (sq_pos_of_pos (by positivity : 0 < (2:ℝ)*2^m))
  have plus' : 2*(V:ℝ) = (2*2^m)*(Real.exp x + Real.exp (-x)) := by dsimp [x]; linarith [plus,minus]
  have minus' : 2*((U:ℝ)*R) = (2*2^m)*(Real.exp x - Real.exp (-x)) := by dsimp [x]; linarith [plus,minus]
  have scaled : (b:ℝ)*(2*((U:ℝ)*R))^2 < d*(2*(V:ℝ))^2 := by
    rw [plus',minus',mul_pow,mul_pow]
    linarith only [inequality]
  have unscale : (b:ℝ)*(((p*(p-8):ℕ):ℝ)*(U:ℝ)^2) < d*(V:ℝ)^2 := by
    rw [←sq]; nlinarith only [scaled]
  have unscaleZ : (b:ℤ)*(((p*(p-8):ℕ):ℤ)*U^2) < (d:ℤ)*V^2 := by exact_mod_cast unscale
  have powEq : (4:ℤ)*4^m=2*2^(ℓ+2) := by
    rw [show (4:ℤ)^m = 2^(2*m) by rw [pow_mul]; norm_num,me]; ring
  have norm' : V^2=((p*(p-8):ℕ):ℤ)*U^2+2*2^(ℓ+2) := by linarith [norm,powEq]
  refine ⟨b,d,U.natAbs,V.natAbs,hdb,hmod,hds,divs _ (Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr (div mo))),odd.natAbs,?_,?_⟩
  · simp only [←pow_two]
    exact_mod_cast (by simpa only [Int.natCast_natAbs, sq_abs] using norm' :
      (V.natAbs:ℤ)^2 = ((p*(p-8):ℕ):ℤ)*(U.natAbs:ℤ)^2+2*2^(ℓ+2))
  · simp only [←pow_two]
    exact_mod_cast (by simpa only [Int.natCast_natAbs, sq_abs] using unscaleZ :
      (b:ℤ)*(((p*(p-8):ℕ):ℤ)*(U.natAbs:ℤ)^2) < (d:ℤ)*(V.natAbs:ℤ)^2)

/-- For every target prime, a nonempty arc of an irrational rotation supplies
integer Pell witnesses for every prime index in the 1 modulo 4 branch. -/
theorem exists_split_arc {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ∃ θ δ : ℝ, Irrational θ ∧ 0<δ ∧ ∀ ℓ, ArcIndex θ δ ℓ → SplitWitness p ℓ := by
  let u : ℤ := (p-4:ℕ)
  let D : ℤ := (p*(p-8):ℕ)
  let R := Real.sqrt (D:ℝ)
  let A := ((u:ℝ)+R)/2
  let B := ((u:ℝ)-R)/2
  have s0 : 0<p-8 := by omega
  have up : 0<u := by dsimp [u]; exact_mod_cast (by omega : 0<p-4)
  have dp : 0<D := by dsimp [D]; positivity
  have rp : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast dp)
  have sq : R^2=(D:ℝ) := Real.sq_sqrt (by exact_mod_cast dp.le)
  have disc : u^2-D=16 := by
    dsimp [u,D]
    push_cast [Nat.cast_sub (by omega : 4 ≤ p), Nat.cast_sub (by omega : 8 ≤ p)]
    ring
  have di : (u:ℝ)^2-D=16 := by exact_mod_cast disc
  have prod : A*B=4 := by dsimp [A,B]; nlinarith
  have odd : Odd u := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [u]
    exact_mod_cast (Nat.odd_iff.mpr (by omega) : Odd (p-4))
  have ns : ¬IsSquare ((2*u)^2*D) := by
    simpa only [u,D,Nat.cast_mul,Nat.cast_ofNat] using disc_nonsquare hp big
  obtain ⟨a,ax,ay⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by positivity) ns
  let e := (a.x:ℝ)+a.y*(2*(u:ℝ)*R)
  have er : 1<e := by
    dsimp [e]
    have := (show (1:ℝ)<a.x by exact_mod_cast ax)
    have pos : 0<(a.y:ℝ)*(2*(u:ℝ)*R) := by positivity
    linarith
  have ht := Real.log_pos er
  have ha : 0<A := by dsimp [A]; positivity
  have orbit := make_orbit sq (by dsimp [A,B]; ring : A+B=(u:ℝ)) prod
    (by dsimp [A,B]; ring) ha odd a (lt_trans zero_lt_one er)
  obtain ⟨b,d,hd,hdb,h4,hs,hv⟩ := parameters hp big
  obtain ⟨δ,hδ,all⟩ := seed_from_orbit ht (by simpa only [D,Int.cast_natCast] using sq)
    orbit hd hdb h4 hs hv
  exact ⟨_,δ,orbit_irrational orbit rp ht,hδ,all⟩

theorem exists_seed_arc {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    ∃ θ δ : ℝ, Irrational θ ∧ 0<δ ∧ ∀ ℓ, ArcPrime θ δ ℓ → PellSeed p ℓ := by
  obtain ⟨θ,δ,irr,pos,seeds⟩ := exists_split_arc hp big
  exact ⟨θ,δ,irr,pos,fun ℓ h => ⟨h.1,seeds ℓ h.2⟩⟩

open scoped Classical

/-- Qualitative prime rotation input; independent of all dyadic and Pell objects. -/
def PrimeRotationLowerBound : Prop := ∀ θ δ : ℝ, Irrational θ → 0<δ →
  ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c*(Nat.count Nat.Prime N:ℝ) ≤ (Nat.count (ArcPrime θ δ) N:ℝ)

theorem pellSeedShare_of_prime_rotation (rotation : PrimeRotationLowerBound)
    {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) : PellSeedShare p := by
  obtain ⟨θ,δ,irr,pos,seeds⟩ := exists_seed_arc hp big
  obtain ⟨c,hc,K,lower⟩ := rotation θ δ irr pos
  refine ⟨c,hc,K,fun N hN => (lower N hN).trans ?_⟩
  exact_mod_cast (Nat.count_mono_left (n:=N) (fun ℓ _ => seeds ℓ))

/-- The prime equidistribution statement in the manuscript, restricted to the
residue class 1 modulo 4. Counts are divided by the number of all primes below N. -/
def PrimeIntervalDistribution : Prop := ∀ θ β a b : ℝ, Irrational θ → 0 ≤ a → a<b → b ≤ 1 →
  Filter.Tendsto (fun N : ℕ =>
    (Nat.count (fun ℓ : ℕ => ℓ.Prime ∧ ℓ%4=1 ∧ a ≤ Int.fract (θ*ℓ+β) ∧
      Int.fract (θ*ℓ+β)<b) N:ℝ) / (Nat.count Nat.Prime N:ℝ))
    Filter.atTop (nhds ((b-a)/2))

theorem rotation_lower_of_interval_distribution (dist : PrimeIntervalDistribution) :
    PrimeRotationLowerBound := by
  intro θ δ irr pos
  let w := min δ 1
  have hw : 0<w := lt_min pos zero_lt_one
  have lim := dist θ θ 0 w irr le_rfl hw (min_le_right ..)
  let good := fun ℓ : ℕ => ℓ.Prime ∧ ℓ%4=1 ∧ 0 ≤ Int.fract (θ*ℓ+θ) ∧ Int.fract (θ*ℓ+θ)<w
  have sub (ℓ : ℕ) (h : good ℓ) : ArcPrime θ δ ℓ := by
    refine ⟨h.1,h.2.1,-⌊θ*ℓ+θ⌋,?_⟩
    rw [Int.cast_neg,show ((ℓ:ℝ)+1)*θ + -(⌊θ*ℓ+θ⌋:ℝ) = Int.fract (θ*ℓ+θ) by rw [Int.fract]; ring,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact lt_of_lt_of_le h.2.2.2 (min_le_left ..)
  have lower := lim.eventually (lt_mem_nhds (show w/4<(w-0)/2 by linarith))
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp lower
  refine ⟨w/4,by positivity,max K 3,?_⟩
  intro N hN
  have primeCount : 0 < Nat.count Nat.Prime N := by
    have hl := Nat.count_strict_mono (p:=Nat.Prime) Nat.prime_two (show 2<N by omega)
    omega
  have lower' : w/4 < (Nat.count good N:ℝ)/(Nat.count Nat.Prime N:ℝ) := by
    simpa only [good] using hK N (by omega)
  have bound := (lt_div_iff₀ (by exact_mod_cast primeCount)).mp lower'
  exact bound.le.trans (by exact_mod_cast Nat.count_mono_left (n:=N) (fun ℓ _ => sub ℓ))

theorem pellSeedShare_of_interval_distribution (dist : PrimeIntervalDistribution)
    {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) : PellSeedShare p :=
  pellSeedShare_of_prime_rotation (rotation_lower_of_interval_distribution dist) hp big

theorem classification_of_prime_rotation (rotation : PrimeRotationLowerBound)
    {h : ℕ → ℤ} (H : OddSign h) :
    (¬HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h :=
  classification_of_pell_counts (fun _ big hp => pellSeedShare_of_prime_rotation rotation hp big) H

end PellConstruction
end DyadicSign
