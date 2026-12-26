# Quantitative stability under heterogeneous school weights, and minimal instability

## Source and scope

Grigorii Siialov and Alex Suzdaltsev, [Stability in Matching with Negative Externalities via Leximin, arXiv:2612.37235v1](https://arxiv.org/html/2612.37235v1), §2 specifies pairwise stability and justified envy; §3 Proposition 1 proves stability and paths to stability for school-independent proportional weights by block-associated swaps and normalized leximin. Their §5 gives a 62-student, two-school instance with school-specific weights and common priority having no stable matching. Sections 5–6 interpret instability qualitatively in terms of sensitivity of resource allocation to school and individual. We use their exact model and adapt their leximin device, fully crediting this prior work. We quantify the sensitivity, obtain a sharp approximate stability factor near the school-independent case, and reduce the minimum unstable population to three. These are extensions, not claims that nonexistence itself is new. [Gusev–Nesterov–Reshetov–Suzdaltsev, Games Econ. Behav. 147 (2024), 38–51](https://doi.org/10.1016/j.geb.2024.06.001) already proves exact stability without binding capacities for two resources (as also cited by source §5). Targeted searches did not identify the following capacitated sensitivity theorem; no priority assertion.

There are n students and m schools, all mutually acceptable. School s has capacity q_s>=1, resource R_s>0, and positive weight w_i^s for each student i. Utility at s with occupants S is R_s w_i^s/(sum_{j in S} w_j^s); unmatched utility is zero. Each school has the same strict priority order, and weights respect this order weakly (higher priority has at least as high weight at every school). The usual strict version has strictly higher weights whenever priority is higher. Students' preferences are their utility comparisons. A possible block moves an outsider i to a vacant seat if there is one; if the school is full, it evicts some occupant j of lower priority. To check justified envy test replacement of any such j, even at a school with vacancies. The destination utility is that after the indicated addition or replacement, not the value in the old coalition. A matching is K-stable, K>=1, if every such possible block gives i at most K times her current utility, and K-envy-free if every such possible replacement gives at most K times current utility. This includes zero utility literally, so an unmatched student cannot have any available move to obtain positive utility. At K=1 these are precisely source pairwise stability and absence of justified envy (individual rationality is automatic). Define the gain of a matching as the smallest such K for stability alone, or infinity if an unmatched student could enter.

For school-indexed weight vectors put
D = max_{s,t,i,j} (w_i^t/w_i^s)/(w_j^t/w_j^s) >=1.
This is a scale-invariant measure of departure from school-independent relative weights: D=1 iff w_i^s=a_i b_s with positive factors (choose any reference school). It is the exponential of the diameter for Hilbert's projective metric on positive weight vectors.

## 1. General quantitative existence and paths

**Theorem 1.** Define
M_st = max_i w_i^t/w_i^s,       d_st = log M_st,
K_* = exp(max over directed cycles of the mean of d_st along the cycle).
Loops of weight zero are included. There is a matching that is simultaneously K_*-stable and K_*-envy-free. Under strict weight ordering along the common priority order, a path of actual source blocks from every matching reaches a K_*-stable matching. Moreover
1 <= sqrt(D) <= K_* <= D^(1-1/m)
for m>=2; for m=1, K_*=1. In particular two schools always admit a sqrt(D)-stable and sqrt(D)-envy-free matching, under arbitrary capacities and numbers of students.

**Scaling identity.** Scaling all weights of a school by a positive constant c_s does not change any payoff, priority or matching possibility. The least possible value, over such scalings, of max_{i,s,t} (c_t w_i^t)/(c_s w_i^s) is exactly K_*. Indeed, writing gamma_s=log c_s, the condition that this maximum be at most exp(L) is the difference-constraint system
gamma_t <= gamma_s + L - d_st
for all ordered school pairs. Summing around any directed cycle necessitates L>= its mean d. Conversely, if this holds, the arc weights L-d_st have no negative cycle. Adjoin a new source with zero edges to every vertex and take shortest-path distances (finite, since a shortest path can be chosen simple after deleting nonnegative cycles). These distances satisfy all the displayed constraints. Hence the minimum is attained at the largest cycle mean; it suffices to consider simple cycles and loops.

The length-two cycle s,t has mean (d_st+d_ts)/2. Since max_{s,t}(d_st+d_ts)=log D, this gives the lower bound sqrt(D) on K_*. For a simple cycle of length k>=2 choose a student attaining the maximum on one of its edges. Subtract that student's log-weight difference along each edge. The differences telescope to zero, one resulting term is zero, and every other term lies between zero and log D by definition. Thus the cycle mean is at most (1-1/k)log D <= (1-1/m)log D. Loops have mean zero. This proves the claimed bounds. In the two-school case the only nontrivial simple cycle is the length-two cycle, so equality K_*=sqrt(D) holds.

**Leximin proof.** First assume strictly ordered weights. Restrict to matchings assigning the highest-priority min(n,sum_s q_s) students, no others. This class is nonempty by capacities. No unmatched student can block or have justified envy: if any unmatched student exists all seats are filled by higher-priority students. Choose among the restricted matchings a maximizer in leximin order of the vector of normalized utilities
v_i = R_s/(sum_{j in S} c_s w_j^s) when i is assigned to school s with occupants S,
and v_i=0 when unmatched. Here c_s are optimal school scalings as above. Then u_i=c_s w_i^s v_i is the actual utility. A possible block or replacement whose actual utility ratio exceeds K_* implies v'_i>v_i, because its destination/source scaled weight ratio is at most K_*.

For such a move into a vacancy, the mover goes to the destination and the source loses her weight. Source occupants remaining there strictly improve normalized utility, the mover's normalized utility strictly increases, and any harmed destination occupants all end at the mover's new normalized utility v'_i>v_i. Thus no coordinate decreases to a value at most the old mover value v_i, while a coordinate equal to v_i increases strictly. Sorted leximin strictly improves.

For a replacement, i has higher priority than evicted j; both schools rank their weights in this order. Immediately assign j to the seat vacated by i at her source. The destination load increases (i replaces lighter j), the source load strictly decreases (j replaces heavier i). Every former source student, including i, now has normalized utility strictly above the old source normalized utility v_i. All destination students who remain there have new normalized utility v'_i>v_i; the evicted j gets the new source normalized utility, also greater than v_i. All old destination occupants were on a normalized utility at least v'_i. Thus again no harmed coordinate reaches or falls below v_i, and the number of coordinates at or below v_i strictly decreases without any change below that level. Leximin strictly improves. The replacement argument applies whether destination was full or not, so it covers justified envy as well as blocks. Both constructions stay in the restricted matching class. The contradiction proves simultaneous K_*-stability and K_*-envy-freeness.

With weakly ordered weights, multiply every student's weights across all schools by one common factor exp(epsilon times her reverse priority rank). They become strictly ordered; D and every M_st are unchanged exactly. For each epsilon>0 find the matching just established. A single matching recurs along a subsequence epsilon decreasing to zero, since there are finitely many. All payoff comparisons in that matching are continuous in the weights (positive denominators, unmatched utility fixed zero), and priorities/capacities are fixed. Taking the limit establishes the same weak inequalities at K_*. No claim of an exact strict-priority perturbation path in the original tied instance is required.

For the path claim with strictly ordered weights, start at any matching and fill vacancies with unmatched students, then (if all seats are full) replace any lower-priority assigned student by an unassigned higher-priority student until the assigned top-priority set is reached. All are actual blocks from utility zero to positive, and the latter stage strictly improves the priority sum of the assigned set. If everyone fits, assigning everyone suffices. Now whenever a block gains a factor greater than K_* take the single vacancy move or the above pair of moves. In a full replacement, the student evicted is unmatched in the intermediate matching and takes the vacant source seat, hence this is also an actual block. The end of each one- or two-block operation strictly improves the finite leximin ordering. Consequently after finitely many operations there is no block gaining more than K_*. No polynomial bound on these paths, nor absence of smaller-gain cycles, is claimed.

**Sharpness of the scaling inequality (not a matching lower bound for m>=3).** For m>=2 and any D>=1 put L=log D. Use m students, one per edge of the cyclic sequence of m schools. For student i, prescribe the cyclic increments of log weights from school s to the next: increment (m-1)L/m on edge i, and -L/m on all other edges. They sum to zero, so define the weights by integration around the cycle. Add a sufficiently separated student-specific constant to each log weight across all schools to enforce any common strict priority order. This does not change cross-school ratios. Along a directed path of length h between different schools (1<=h<m), the log differences over students have two values, -hL/m and (m-h)L/m, differing by exactly L. Thus the projective diameter is D, and the maximum along each cyclic edge is (m-1)L/m. Its mean attains the upper bound, proving K_*=D^(1-1/m) is possible as a scaling parameter. This does not prove tightness of the matching bound for m>=3.

## 2. Sharp two-school factor for 1<=D<=2

**Theorem 2.** Over all such markets with two schools and projective diameter at most D, the supremum of the optimum multiplicative stability factor is exactly sqrt(D) for 1<=D<=2. The supremum for simultaneous approximate stability and approximate no-justified-envy is the same on this range. Already one school with capacity two and the other with nonbinding capacity realizes the limiting lower bound. For every D>1, however close to one, there is a finite market with projective diameter at most D and no stable matching.

We give an explicit family, with school B of capacity two and resource one, and school A of capacity n and resource r>0. There are two distinguished students 1,2, and h>=1 low students whose weights are all l in both schools; C=h l denotes their total weight. Fix a target D0>1, and take weights
w_1^A=a=D0 x, w_2^A=1, w_1^B=x=1+eta, w_2^B=1,
with 0<l<1, eta>0. Priority is 1 above 2 above the lows, with an arbitrary fixed strict ordering of the lows. School weight ordering is respected. The exact projective diameter is a/x=D0, since the cross-school ratio for student 1 differs by this factor from the ratio one of all other students.

Define
U = [x/(x+1)] (a+C)/a,
L = (1+C-l)/(x+1).
Then
L/U = (a/x) (1+C-l)/(a+C) = D0 (1+C-l)/(a+C).
For sufficiently large C this exceeds one. Set r=sqrt(U L), so U<r<L, and let z=sqrt(L/U)=r/U=L/r.

There is no difficulty with unmatched students: if one exists there is a vacancy at A, so her positive utility there is an available block from zero. Thus any matching with finite stability factor puts all students either A or B. Its B-occupant set has size at most two. We list a certified gain in each possible type of subset.
- B contains {1,2}. Student 1 leaves B for A, with gain ratio r/U=z. Student 2 would leave only if r>(1+C)/(x+1), which is greater than L>r. All lower-priority students at A cannot evict either B occupant. Thus the gain of this matching is exactly z.
- B contains 1 but not 2 (alone or with a low). Student 2 joins B, or evicts its low student, with gain ratio at least L/r=z. This is because her utility at A is at most r/(1+C-l), while she would get 1/(x+1) at B.
- B contains 2 alone. A low student enters B, with ratio (a+C)/(r(1+l)): her old utility is r l/(a+C), new utility l/(1+l).
- B contains 2 and a low, or contains neither distinguished student. Student 1 enters B, evicting 2 if present together with a low, or evicting a low if B has two lows. In all cases at most one low remains with her. Her new utility is at least x/(x+l). Her old A load is at least a+C-l (if B has two lows and neither distinguished student, it is a+1+C-2l >= a+C-l). Hence this gain is at least
[x/(x+l)] (a+C-l)/(r a).

Take a sequence eta->0, l->0, C=h l->infinity (e.g., eta=1/k, l=1/k, h=k^3 for integers k->infinity), keeping D0 fixed. Then a->D0, r/C->1/(2 sqrt(D0)), z->sqrt(D0). The two latter certified gain bounds converge respectively to 2 sqrt(D0) and 2/sqrt(D0). For 1<D0<2, both exceed sqrt(D0), so for all sufficiently large k these bounds exceed z, and the optimum stability factor is exactly z (attained at B={1,2}). At D0=2 the second limiting bound equals sqrt(2); the resulting lower bound on the optimum (minimum over these four types of certified gain) still converges to sqrt(2), and the B={1,2} upper witness converges there too. Thus for every 1<D0<=2 the supremum is at least sqrt(D0). Theorem 1 gives the equal upper for simultaneous approximate stability and envy-freeness, which implies the same lower and upper for stability alone. For D=1 stability already follows from the source and Theorem 1. For D>2, taking D0=2 supplies the lower bound sqrt(2), and Theorem 1 supplies sqrt(D); we do not claim the exact factor outside [1,2].

In the family with ties among low weights, make all weights strictly ordered if desired by multiplying each student's weights at both schools by a slightly decreasing factor by priority. The cross-school diameter is unchanged exactly. Every matching type has a certified strictly improving deviation when the displayed lower bound exceeds one. Since a finite instance has finitely many matchings, sufficiently small perturbations preserve the strict lower bounds up to an arbitrarily small error; therefore the same supremum holds in the strict-weight subclass.

The sensitivity statement follows by taking D0 arbitrarily close to one. School-independent relative weights guarantee exact stability, but no positive radius in this scale-invariant metric around them guarantees exact stability, even for two schools with the same priority order. Nevertheless multiplicative stability degrades at most sqrt(D) and this is the sharp worst-case guarantee for D<=2. In particular as D decreases to 1 the unavoidable worst-case relative error is sqrt(D)-1 ~ (D-1)/2.

For a completely rational explicit sequence of unstable instances without asymptotic selection of r, take integer t>=2, a=t+1, B weight x=t+1/4 for student 1, and both weights t for student 2, with 3t low students of weight 1 at both schools. (This is a rescaling of the preceding type, not its fixed-D limit.) Set
U = [ (t+1/4)/(2t+1/4)] (4t+1)/(t+1),
L = (4t-1)/(2t+1/4),
r=(U+L)/2.
Here U<L iff (t+1/4)(4t+1)<(4t-1)(t+1), equivalent to t>5/4. The same four subset checks apply with the low-entry gain (4t+1)/(r(t+1))>1, since r<L<2. The high-1 entry gain from the final type is at least
(t+1/4)/(t+5/4) * 4t/[r(t+1)] >1,
where the last inequality follows already with r=L: clearing positive denominators reduces to
(4t+1)*4t*(8t+1) > 4(4t-1)*(4t+5)*(t+1),
or, after cancellation and expansion, 16t^3-20t^2-10t+5>0, true for t>=2 since it is at least 12t^2-10t+5. Thus all matchings are unstable. The diameter is (t+1)/(t+1/4)=1+3/(4t+1), and the population is 3t+2. This is an exact rational instability family whose relative-weight heterogeneity vanishes at rate O(1/n).

## 3. Minimal nonexistence instance

**Theorem 3.** In this model at most two students always admit a stable matching, even for arbitrary positive school-specific weights and priorities. Three students suffice for nonexistence, with common strict priority and strictly ordered weights at both schools.

For one student assign any largest-resource school. For two, let A have largest resource; if there is another school, let B have largest resource among the others. If A has capacity one, place the student it prefers at A and the other at B (or leave her unmatched if only A exists). The first obtains the globally largest possible individual payoff, and the other obtains the best payoff at any school other than A, with no priority to evict at A. If A has capacity at least two, test placing both there. If neither wants to leave for an empty other school, this is stable. Otherwise a student who strictly prefers the highest-resource alternative B alone to sharing A with the other student can be placed alone at B, with the other student alone at A. The A student already has the largest possible payoff among all schools. The B student has the largest possible payoff outside A, and by choice does not prefer joining A. This is stable. If no B exists the all-at-A placement is stable. This covers ties in resources or preferences because blocks require strict gain.

For three students, schools A,B of capacities 3,2, resources r and 1, weights
(a_1,a_2,a_3)=(5,2,1), (b_1,b_2,b_3)=(6,5,1),
both prioritizing 1 above 2 above 3, take r=2/3. All seven complete matchings are listed by B's occupant subset, along with a blocking move and its old/new utility:
- empty: 3 to B, 1/12 -> 1;
- {1}: 2 to B, 4/9 -> 5/11;
- {2}: 3 to B, 1/9 -> 1/6;
- {3}: 1 to B, 10/21 -> 6/7;
- {1,2}: 1 to A, 6/11 -> 5/9;
- {1,3}: 3 to A, 1/7 -> 2/9;
- {2,3}: 1 to B replacing 2, 2/3 -> 6/7.
All inequalities are strict, and incomplete matchings have an unmatched student with an available A seat. This proves minimal population.

In fact precisely the open interval 36/55<r<15/22 is unstable for these fixed weights. For a given B subset, all A-to-B comparisons give lower bounds on r and all B-to-A comparisons give upper bounds. Direct substitution yields the following stable intervals (empty if lower exceeds upper):
 B empty: [8,infinity)
 B={1}: [15/22,8/5]
 B={2}: [1,4]
 B={3}: [35/12,8]
 B={1,2}: (0,36/55]
 B={1,3}: empty (lower 5/11, upper 3/7)
 B={2,3}: [6/7,1].
Their union is exactly (0,36/55] union [15/22,infinity). At an interior r of the gap, B={1} has gain exactly (15/22)/r (other student at A has smaller gain and student 1 gets one at B), and B={1,2} has gain exactly r/(36/55) (other high does not want to move A, low cannot evict). All other subset types have strictly larger gain than sqrt(25/24): for empty use 8/r; for {2} use 1/r; for {3} use 6/(5r); for {1,3} use 7r/3; for {2,3} use 6/(7r). At all r in the gap these exceed sqrt(25/24), by the endpoints. Hence the exact best stability factor on this gap is
min( (15/22)/r, r/(36/55) ),
and its maximum over r>0 is sqrt(25/24), at r=sqrt((36/55)(15/22)). At r=2/3 the exact factor is 55/54.

Finally, if there are two schools with A nonbinding and B of capacity one, there is always exact stability for any school-specific weights/priorities. Begin with all at A. If no student prefers B alone, stop. Otherwise assign B to the highest B-priority student who prefers B alone to her payoff when all attend A. She will not return to A, since that recreates the old coalition. All remaining students have weakly greater utility at A than when she was there, so a higher B-priority student who did not prefer B then still does not; lower-priority students cannot evict her from B. This proves stability and shows necessity of a genuinely nontrivial capacity in the three-person witness.

## Limitations

This is a theoretical result for proportional school-weight utility, common priority compatible with weights, universal acceptability, and fixed resource profiles. It does not establish exact stability for D>1, nor a sharp approximate factor for D>2 or for more than two schools. The general scaling extremal is only an algebraic extremum, not a matching lower bound. The source's exact school-independent result and its qualitative nonexistence counterexample are fully credited. The replay verifies bounded rational examples and algebra; the analytic proofs and limiting construction establish the general results.
