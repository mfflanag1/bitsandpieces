# M1(D,w) structure, matroid class, and the rank-3-vs-4 dodge

Theory backbone for ACZ Question 8.1 at rho=4 (= unit Woodall, tau=3, rho>=4).
Source: Abdi-Cornuejols-Zlatin, "On packing dijoins in digraphs and weighted
digraphs", arXiv:2202.00392 (SIDMA 37(4):2417-2461, 2023). Theorem/def numbers
verified against the PDF. Tags: PROVEN / FROM-ACZ / FROM-LIT / CONJECTURED.

--------------------------------------------------------------------------------
## 0. Setting and primitives (FROM-ACZ, verbatim where quoted)

- (D=(V,A),w) a **sink-regular weighted (tau,tau+1)-bipartite digraph**, w in {0,1}^A.
  Sink-regular => every sink is inactive (degree tau); every **active** vertex is a
  source. (Def 3.1: "A vertex v is active if w(delta(v)) = tau+1, inactive if
  w(delta(v)) = tau." a(U) = active vertices in U.)
- **disc** (Def 3.6): disc(u)=+1 for a sink, -1 for a source; disc(U)=sum_{u in U}
  disc(u) = (#sinks in U) - (#sources in U). disc is a MODULAR function on 2^V.
- **rounded 1-factor** J (Def 3.3): subset of arcs with |J cap delta(v)| = deg(v)/tau
  rounded up/down at each v; = vertex-disjoint union of single arcs and "dyads"
  (pairs of arcs at one active vertex). **dc(J)** = dyad centers (all active/sources).
- Lemma 3.7(1): |a(V)| = tau * disc(V), and **rho(tau,D,w) = disc(V)** = rank of M1.
- Lemma 3.7(2): for every dicut delta^+(U), w(delta^+(U)) = |a(U)| - tau*disc(U).
- Lemma 3.8(3): a rounded 1-factor J is a **dijoin** iff |dc(J) cap U| >= 1+disc(U)
  for every dicut delta^+(U). ("being a dijoin is solely a function of dyad centers.")

--------------------------------------------------------------------------------
## 1. Exact definition of M1(D,w)  (FROM-ACZ, verbatim)

Remark 4.1: U := {U subset V : delta^+(U) is a dicut of D} is a **crossing family**.
(Crossing: U cap W != empty and U u W != V; closed under cap,u on crossing pairs.)

**Theorem 4.6 (verbatim).** "{Q subset V : |Q| = disc(V); |Q cap U| >= 1 + disc(U)
for every dicut delta^+(U) of D}, if nonempty, is the set of bases of a matroid."

Construction of that matroid (verbatim proof): the complements are
  {R subset V : |R| = |V| - disc(V), |R cap U| <= |U| - 1 - disc(U)  for all U in U}.
"Since g(U) := |U| - 1 - disc(U) is a modular, hence submodular, function, ... it
follows from **Theorem 4.2** that the family forms the set of bases of a matroid,"
so the sets Q are the bases of the **dual** matroid.

**Theorem 4.2 (Frank & Tardos [21]; Schrijver 49.7a), verbatim.** "Let U be a
crossing family over ground set V, g:U->Z a crossing submodular function, and k>=1
an integer. Then {B subset V : |B|=k; |B cap U| <= g(U) for all U in U}, if nonempty,
is the set of bases of a matroid."

**Definition 4.7 (verbatim).** "Let M1(D,w) be the matroid over ground set a(V) whose
bases are the sets in {Q subset a(V) : |Q| = disc(V), |Q cap U| >= 1 + disc(U) for
every dicut delta^+(U) of D}."  = restriction to a(V) of the Theorem-4.6 matroid.

Supporting:
- **Theorem 4.3 (Fujishige [22]; Schrijver 49.8):** the system x(V)=k;
  x(U)<=g1(U) forall U in C1; x(U)<=g2(U) forall U in C2 (two crossing families) is
  **box-TDI**. => the base polytope of M1 is integral.
- **Theorem 4.4 (Edmonds):** the base polytope of a matroid has the **integer
  decomposition property (IDP)**.
- **Theorem 4.8:** the ground set a(V) can be partitioned into **tau** bases of M1
  (via box-TDI + IDP applied to (1/tau)*chi_{a(V)}).

**Rank / independence (derived, PROVEN from Def 4.7 by matroid duality):**
On ground set a(V) (all active, all sources; |a(V)| = tau*disc(V)):
- rank(M1) = disc(V) = rho.
- **Dual description (cocount / sparsity):** the dual M1* has bases
    {R subset a(V) : |R| = (tau-1)disc(V), |R cap U| <= |a(U)| - 1 - disc(U)
                     for every dicut delta^+(U)},
  i.e. M1* is the **count/sparsity matroid** with upper-bound function
  f(U) = |a(U)| - 1 - disc(U) over the dicut crossing family (restricted to a(V)).
  [Using |a(U)| = w(delta^+(U)) + tau*disc(U) from Lemma 3.7(2).]
- Independent sets of M1 (equivalently): I is independent iff I extends to a Q with
  |Q cap U| >= 1+disc(U) on all dicuts; concretely the rank function is the
  Frank-Tardos / Dilworth-truncation min over laminar (crossing-free) subfamilies.

Companion matroid **M0(D,w)** (Def 5.4-5.6, Lemma 5.7): bases = "bimatchable" sets =
dc(J) for rounded 1-factors J in A1. Bases characterized by |Q|=disc(V),
|Q cap U| >= disc(U) for dicuts of D[A1] (note: **disc(U), not 1+disc(U)**).
**Theorem 5.5: M0 is ALWAYS strongly base orderable** (it is a transversal/matching-type
matroid; exchanges realized by alternating paths, Lemma 5.3).
**Remark 5.10 (w=1):** since A1=A, every basis of M1 is a basis of M0; so for w=1,
Q is a basis of M1 iff Q is "admissible" (common basis of M0,M1).

--------------------------------------------------------------------------------
## 2. Which matroid class is M1?  (classification)

**FROM-ACZ (by construction): M1 is a matroid induced by a crossing-submodular
function via Frank-Tardos (Thm 4.2).** More precisely, because disc is MODULAR, the
defining function g(U)=|U|-1-disc(U) is modular, so:

- **M1* is a COUNT / (generalized) SPARSITY matroid**: bases/independent sets cut out
  by upper bounds |R cap U| <= f(U), f = |a(U)|-1-disc(U), over the crossing family of
  dicuts. Equivalently M1 itself is a "dicut-COVERING" matroid (lower bounds
  |Q cap U| >= 1+disc(U)). (PROVEN, from Def 4.7 + duality.)
- Its **rank function is of Dilworth-truncation type** (Frank-Tardos min-formula over
  crossing-free subfamilies). (FROM-LIT, standard for Thm-4.2 matroids.)
- It is NOT the Dilworth truncation of a *partition* matroid in general (that subclass
  is base-orderable; M1 is not — see next bullet). (PROVEN by the counterexample.)

**PROVEN — M1 is NOT in general a gammoid / transversal matroid / dual-transversal.**
Justification: ACZ Section 7 exhibits M1(D27,w27) ~= **M(K4)** (and M1(D27,1) has an
M(K4) restriction on Q1 u Q2). M(K4) is not base-orderable (Wikipedia/Brualdi), hence
not strongly base-orderable; gammoids, transversal matroids and their duals are ALL
strongly base-orderable (FROM-LIT). Gammoids are minor-closed, so an M(K4) restriction
rules out gammoid. => M1 is strictly more general than the gammoid family; it can
contain M(K4). This is exactly why the packing proof is hard.

Contrast: **M0 IS a transversal/matching-type matroid (hence SBO, Thm 5.5).** The whole
difficulty of Woodall/Q8.1 is concentrated in M1's non-SBO-ness, i.e. in the "+1"
offset (dijoin vs mere 1-factor).

Summary label: **M1 = (dual of a) crossing/modular COUNT matroid ("dicut-covering
matroid"); representable/not is open; NOT a gammoid; can be M(K4).**

--------------------------------------------------------------------------------
## 3. Why the rho=3 dodge works and what breaks at rho=4  (FROM-ACZ Section 6-7)

**The dodge (Thm 6.8 / Lemma 6.7).** Goal: among disjoint bases Q1..Qtau of M1 (rank 3),
pick them so that **M1|(Q1 u Q2) is SBO**. Then Davies-McDiarmid (Thm 5.11, needs BOTH
M0,M1 SBO on that union) + Thm 6.5 give the tau-packing of dijoins.

**Lemma 6.6 (Brualdi), verbatim.** "Up to isomorphism, M(K4) is the ONLY matroid on at
most six elements that is not strongly base orderable."
=> at rank 3, a pair-union Qi u Qj has exactly **6 elements**, so
   (Qi u Qj non-SBO)  <=>  (M1|(Qi u Qj) ~= M(K4)).   [the clean characterization]

**Lemma 6.7 (verbatim).** "Let M be a matroid over 9 elements whose ground set can be
partitioned into bases Q1,Q2,Q3. Then we may choose Q1,Q2,Q3 such that
M|(Qi u Qj) not~= M(K4) for some distinct i,j."

**Mechanism (rank-3 projective-geometry argument, Sec 6.5).** Represent simple rank-3
M geometrically (Lemma 6.11: points + lines; 2 points determine a unique line;
3 collinear points = 3-circuit). Suppose two pair-unions are M(K4). Use Brualdi's
symmetric-exchange (Thm 5.15) to re-choose bases (swap {i,s},{i',t} in/out of Q3).
Then M8 := M|(Q1 u Q2 u {s,t}) is a rank-3, 8-point matroid with THREE M(K4) deletions.
Lemma 6.13 (via Fano F7 / non-Fano F7^-) and Lemma 6.15 force a **4-point line**, i.e.
a **U_{2,4} restriction** M8|{r,pi(r),s,t}. A 4-point line cannot sit inside M(K4)
(M(K4) has no U_{2,4}), so repartitioning Q1 u Q2 into two spanning trees of K4 with
{r,pi(r)} together throws the U_{2,4} into some Q'_1 u Q3, making it != M(K4). QED dodge.
The engine is: **rank-3 projective incidence makes "three coexisting M(K4)s" force a
U_{2,4}, and U_{2,4} is incompatible with M(K4).**

**What breaks at rank 4 (rho=4):**
1. **Uniqueness fails.** A pair-union Qi u Qj now has **8 elements**, rank 4. There are
   MANY non-SBO matroids on 8 elements (M(K4)-plus-stuff, and rank-4 M(K4)-minor
   matroids); "non-SBO" is no longer "= M(K4)". Lemma 6.6's clean equivalence is gone,
   so the whole "avoid the single matroid M(K4)" strategy has no rank-4 analogue.
2. **The PURE-matroid statement is FALSE at rank 4** (PLAN: GF(2) rank-4-on-12
   counterexamples): there exist (even binary) rank-4 matroids on 12 elements
   partitioned into 3 bases with ALL THREE pair-unions non-SBO. Corroborating from the
   literature: Berczi-Schwarcz (arXiv:2302.01445, Remark 2) give a self-dual **rank-4**
   matroid J (Oxley) in Ex(M(K4)) with a partition matroid M where beta(J)=beta(M)=2 but
   beta(J cap M)=3 — i.e. at rank 4, "M(K4)-minor-free" is NOT enough for the
   Davies-McDiarmid conclusion. So the naive excluded-minor dodge cannot be true at
   rank 4 without extra structure.
3. **Geometry is harder.** The rank-3 line-incidence bookkeeping (Lemma 6.11-6.15)
   becomes rank-4 projective-3-space (points/lines/planes); the "coexisting M(K4)s
   force U_{2,4}" lever has no clean 3-space counterpart.

Net: **any rho=4 proof must use REALIZABILITY of M1 (as an actual sink-regular
(3,4)-bipartite digraph), not general/representable matroid theory.**

--------------------------------------------------------------------------------
## 4. Literature (FROM-LIT)

- **Davies & McDiarmid 1976** (Schrijver Thm 42.13): if M0,M1 SBO and each ground set
  splits into tau bases, then it splits into tau **common** bases. (ACZ Thm 5.11.)
- **Gammoids / transversal / partition / their duals are SBO** (Ingleton; Brualdi &
  Scrimger). M(K4) is the smallest non-BO matroid; **a binary (or ternary) matroid is
  SBO iff it has no M(K4)-minor** (equivalently, for binary, BO<=>SBO<=>Ex(M(K4))).
  SBO ( BO ( Ex(M(K4)) strictly (Berczi-Schwarcz Thm; Sims; Ingleton).
- **Berczi & Schwarcz, "Partitioning into common independent sets via relaxing strongly
  base orderability", arXiv:2302.01445 (2023)** — the most relevant sequel-adjacent
  work. Cites ACZ [1] as motivation. Introduces **strongly base REorderable (SBRO)**:
  allow REPARTITIONING A u B into A',B' before finding the strong exchange bijection.
  KEY: **ACZ's Lemma 6.7 is exactly an SBRO-style argument** (they repartition Q1,Q2,Q3).
  Berczi-Schwarcz Cor 8: a binary/ternary matroid is SBRO iff it is base-orderable.
  Their Remark 2 (rank-4 matroid J) shows Ex(M(K4)) is insufficient at rank 4.
  Davies-McDiarmid's own question — does Thm 1 hold if SBO is weakened to BO? — remains
  OPEN. This is the closest existing frame to the rho=4 dodge.
- **ACZ sequels / same group (do NOT resolve Q8.1 at rho=4):**
  * "Dyadic Packing of Dijoins", SIDMA 2024 (24M1647692) — dyadic *fractional* packing
    (Seymour's conjecture), different axis; not the integral rho>=4 case.
  * "Arc connectivity and submodular flows in digraphs", Combinatorica 44 (2024).
  * "Strongly connected orientations and integer lattices", MOR 2026 (to appear).
  None claim [[3,4]] / integral 3-dijoins for rho>=4. **Question 8.1 at rho=4 is open
  in the literature.**
- Excluded minors for SBO form an infinite antichain (arXiv:1507.05521) — reinforces
  that no single/finite excluded-minor dodge exists past rank 3.

--------------------------------------------------------------------------------
## 5. Assessment: is a structural rho=4 dodge reachable via M1's structure?

**Verdict (CONJECTURED / judgment): plausibly reachable but genuinely open; the
decisive lever is the M0/M1 pairing + alternating-path (transversal) exchange
structure, used to constrain M1's symmetric-exchange graph.**

Reasoning:
1. Realizability is NECESSARY (Sec 3 pt 2): pure and even binary rank-4 matroids fail,
   so the proof cannot be a matroid-only excluded-minor argument. Any reachable proof
   is a statement about M1's that arise from sink-regular (3,4)-bipartite digraphs.

2. **The handle is M0, not M1 alone.** M0(D,1) is ALWAYS SBO and shares the ground set
   a(V); for w=1 every M1-basis is an M0-basis (Remark 5.10). M0's SBO exchanges are
   realized concretely by {J1,J2}-alternating paths (Lemma 5.3) in the digraph. The
   non-SBO-ness of M1 is precisely a failure of the exchange bipartite graph between two
   M1-bases to have a **perfect matching** (D27: exchanges {4,1},{4,2},{4,3},{5,3},{6,3}
   have no perfect pairing => M(K4)). Since M0's exchange graph DOES have the strong
   (SBO) matching, the question becomes: **can the dijoin side-constraint (the "+1")
   simultaneously kill the perfect exchange matching on ALL THREE pair-unions?** A
   proof would show the alternating-path structure that certifies M0-SBO can always be
   steered (after repartition, SBRO-style) to preserve the dijoin property on at least
   one pair-union.

3. **A concrete attack.** Formulate "M1|(Qi u Qj) non-SBO" as "no system of
   dijoin-preserving alternating paths simultaneously re-routes the exchanges." All
   three pair-unions non-SBO => a global obstruction in D. Candidate contradiction
   targets provided by the structure: a dicut of weight < tau (violating (tau,tau+1)),
   or a violation of sink-regularity, or a forced U_{2,4}-analogue that IS compatible
   with realizability only when some pair-union is SBO. This mirrors ACZ's rank-3
   "force a 4-point line" but grounded in flows/alternating paths rather than pure
   incidence — the digraph gives the extra structure that abstract rank-4 matroids lack.

4. **Risk / why it may be hard or false.** (a) There is no published proof and the
   Davies-McDiarmid BO-relaxation is itself open. (b) Berczi-Schwarcz's rank-4 J shows
   the exchange obstruction is real at rank 4 even for nice matroids; if some J-like
   matroid is realizable as an M1(D,1) at rho=4, the dodge could FAIL and Q8.1 would be
   negative (which would be a counterexample to unit-Woodall at tau=3 — equally
   valuable). (c) The realizable-M1 class is not yet characterized; without knowing
   whether every M1 is representable / gammoid-adjacent / has bounded "exchange
   defect", the structural lever in pt 2-3 is a program, not a theorem.

**Recommended next concrete step for the theory track:** decide the pivotal sub-question
"**can a bad rank-4 matroid (all three 8-element pair-unions non-SBO, e.g. a binary
rank-4-on-12 witness, or an Oxley-J-based one) be realized as M1(D,1) for a sink-regular
(3,4)-bipartite digraph with rho=4?**" If NO for the known bad witnesses => strong
evidence the dodge holds and points at the realizability invariant to exploit. If YES
for even one => Q8.1 at rho=4 is FALSE and unit-Woodall(tau=3) fails. This is exactly
the CATALOG track (B) with correct tau=3 filtering, and it is the crux.
