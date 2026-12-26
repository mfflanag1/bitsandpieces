# Strictly sharpening the three-source full-history trading-prophet lower bound

## Source and scope

Matthew Schaller, *Trading Prophets under Downward-Closed Constraints*, [arXiv:2612.39816v1](https://arxiv.org/html/2612.39816v1), Section 6, Theorem 6.1 proves the sharp 3/8 current-price ratio for one stock and three independent integrable price sources arriving in hidden-label uniformly random order. Proposition 6.2 gives full-history ratio between 7/16 and (2 sqrt(2)-1)/4 and explicitly leaves its exact value open. We retain the upper bound and improve the lower bound strictly to 513/1172 = 7/16+1/4688. This is a partial answer, not determination of its exact value. The source's model is abstract, frictionless, one share, no capital constraint, known laws. No investment advice or practical trading claim.

## Theorem

For three independent price distributions in uniformly random order, known to a trader but with source labels hidden, the optimal full-history expected profit is at least (513/1172) times the expected prophet profit.

Proof. Denote consecutive observations X,Y,Z and their distinct source labels I,J,K. Subtract the common mixture mean, so source means mu_i sum to zero. Normalize b=E|X-Y|=1 by positive scaling (zero b gives zero prophet benchmark). The prophet per-interval gain is B=b/2=1/2 by symmetry. Put q_i(x)=Pr(I=i | X=x), eta(x)=sum_i q_i(x)mu_i, U=X+eta(X)/2 and u=E|U|. These are the source's quantities. Conditional independence and uniform source order imply E[Y-X|X]=-U. Thus the exact optimal first gain is A_1=u/2 (the mean drift is zero). Put M=E[Z|X,Y]=E[mu_K|X,Y] and D=E dist(M,[X,Y]). Symmetry in X,Y gives the exact second gain A_2=(B+D)/2, as in source Proposition 6.2. With no constraint linking adjacent holdings, maximize each conditional gain by choosing whether to hold on that interval. Therefore the full-history ratio is
rho = (A_1+A_2)/(2B) = 1/4+(u+D)/2.               (1)

For completeness recall the source's current-price bounds and sharpen their equality stability. Define W_ij=3 E[q_i(X)q_j(X)], s_i=W_ii, sigma_i=sgn(mu_i) (sign zero defined as zero), bar_sigma=sum_i q_i sigma_i. W is symmetric, PSD, stochastic, and its eigenvalues lie in [0,1] (stochastic matrix spectral bound plus PSD). In particular W²<=W in PSD order. Jensen gives 1/3<=s_i<=1. Conditioning on I and using mu_i bar_sigma >= |mu_i|(2q_i-1), the source's bound is
u>=E[sigma_I U] >= H=(1/3)sum_i (.5+s_i)|mu_i|.    (2)
Indeed E[sigma_I X]=sum|mu_i|/3; E[sigma_I eta]=E[bar_sigma eta]>=sum_i |mu_i|(2s_i-1)/3.

Let v=E|eta(X)-eta(Y)| and d_i=E|q_i(X)-q_i(Y)| under the distinct-source pair law. The source computes its density relative to two independent mixture draws as (3/2)(1-q(x)·q(y)). In particular for a=q_i(x), b'=q_i(y), fixing independent mixture draws,
(1-q(x)·q(y)) min(a,b') >= (a+b'-2ab') min(a,b') >= ab'(1-ab').
The last inequality follows for a>=b' by slack b'^2(1-a)^2, and symmetrically. Integration gives E min(q_i(X),q_i(Y)) >= (1-s_i²)/6, hence
d_i <= (1+s_i²)/3.
It follows that v<=sum_i |mu_i| d_i <=4H/3<=4u/3, since (1+s²)<=4(.5+s)/3 for 1/3<=s<=1. Also
1=E|X-Y|<=2u+v/2
by substituting X=U-eta(X)/2 and the triangle inequality. Thus u>=3/8, the source sharp current-price guarantee.

New variance control: using the same pair density,
E[q_i(X)q_i(Y)] = (1-sum_j W_ij²)/6.
Consequently E[(q_i(X)-q_i(Y))²]=(2s_i-1+sum_j W_ij²)/3 <=s_i-1/3 by W²<=W. So d_i<=sqrt(s_i-1/3). Combine both bounds to obtain
(4/9)(.5+s_i)-d_i >= (1-s_i)/18.                  (3)
To verify, write t=s_i-1/3. For t>=1/6 the overlap bound leaves slack (1-s_i)t/3 >=(1-s_i)/18. For 0<=t<=1/6 the variance bound minus the proposed right side equals 1/3+t/2-sqrt(t). This function decreases on this interval and at 1/6 is 5/12-1/sqrt(6)>0 (squaring positives). This proves (3).

Put h=u-3/8>=0, Delta=4u/3-v>=0, and
e=(2/3)sum_i |mu_i|(1-s_i).
From 1<=2u+v/2, Delta<=16h/3. From (2), v<=sum |mu_i| d_i and (3), Delta>=sum |mu_i|(1-s_i)/18, so
e<=12 Delta<=64 h.                                (4)
The quantity e also bounds E|eta(X)-mu_I|, since E|q_i(X)-1_{I=i}|=2E[q_i(X)(1-q_i(X))]=2(1-s_i)/3.

Relabel the source means as mu_-=-a, mu_0=a-b', mu_+=b', where a,b'>=0. Ties may be ordered arbitrarily. The average absolute difference of two distinct source means is v_mu=2(a+b')/3. Coupling through I,J gives v_mu>=v-2e. Set sigma'=(-1,0,1) in this source order, bar_sigma'(x)=sum_i q_i(x)sigma'_i, and L=u-E[sigma'_I U]. Then
L=(1/3)(2 E[U^-|I=+] + 2 E[U^+|I=-] + E[|U||I=0])>=0.        (5)
The sign vector does not need to agree with the sign of the middle mean. We have E[sigma'_I U]=(a+b')/3+(sigma'^T W mu)/6. Since W is symmetric stochastic nonnegative and |sigma'_j-sum_i sigma'_i W_ij|<=2(1-s_j), we get sigma'^T W mu/3 >=(a+b')/3-e. Hence
L<=u-(a+b')/2+e/2<=4h+2e,                         (6)
using (a+b')/2>=3(v-2e)/4 and v>=2-4u.

Control the second-period posterior error without assuming that source labels are revealed. Write r_i=Pr(I=i|X,Y), r'_i=Pr(J=i|X,Y). The conditional variance identity for indicators gives
E|1_{I=i}-r_i|=2 E Var(1_{I=i}|X,Y)
<=2 E Var(1_{I=i}|X)=2(1-s_i)/3,
and likewise for J by exchanging X,Y. Since mu_K=-mu_I-mu_J, M=-sum_i mu_i(r_i+r'_i), the triangle inequality yields
E|M-mu_K|<=2e.                                    (7)

On a pair with ordered labels I=+,J=0, mu_K=-a. Since eta is always between -a and b', both X and Y are at least -b'/2 minus their respective negative parts of U (write U_Y=Y+eta(Y)/2). Thus
dist(M,[X,Y])>=min(X,Y)-M
>=a-b'/2-U_X^- -U_Y^- - |M-mu_K|.
For labels I=-,J=0 the symmetric upper-endpoint bound gives
dist(M,[X,Y])>=b'-a/2-U_X^+ -U_Y^+ - |M-mu_K|.
The corresponding reversed label orders give the same conditional expectations. Each ordered pair has probability 1/6. Sum these four pair contributions to D; for the remaining two use D>=0. The constant terms sum to (a+b')/6. The U penalties sum to
(1/3)(E[U^-|I=+] + E[U^+|I=-] + E[|U||I=0])<=L
by (5). The M-error contribution is bounded by its total across all pairs, <=2e by (7). Therefore
D >= (a+b')/6-L-2e >= v/4-L-2.5e
  >= 1/8-5h-4.5e >= 1/8-293h,                    (8)
where v>=1/2-4h, (6) and (4) were used. No sign assumption on mu_0, no density or finite-support assumption, and no absence-of-ties assumption is needed.

Finally (1) says rho=7/16+(h+D)/2. With h>=0 and D>=max(0,1/8-293h), the minimum of h+D on this piecewise-linear lower envelope occurs at h=1/(8*293). Therefore rho>=7/16+1/(16*293)=513/1172. QED.

## Source credit and boundary

The one-interval expected-optimum formulas, posterior overlap bound, current-price constant 3/8 and prior 7/16 lower / (2sqrt(2)-1)/4 upper are explicitly source results. The new contributions are (3) and the stability-to-second-stage-distance comparison (4)–(8), improving the stated lower bound. The exact full-history minimax constant remains unknown. The result uses only abstract normalized integrable source distributions and is unchanged by common translation; no empirical market conclusions are asserted.
