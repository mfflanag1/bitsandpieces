"""Exact all-class check of the Fourier projection via integer Ramanujan sums."""

from math import gcd, isqrt


def mobius(n):
    sign = 1
    k = 2
    while k*k <= n:
        if n % k == 0:
            n //= k
            if n % k == 0:
                return 0
            sign = -sign
        k += 1
    return -sign if n > 1 else sign


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def smooth_part(q, y):
    residue = q
    for k in range(2, y+1):
        while residue % k == 0:
            residue //= k
    return q//residue


def verify(seq, qmax):
    counts = [[0] * d for d in range(qmax+1)]
    for d in range(1, qmax+1):
        for n, weight in enumerate(seq):
            counts[d][n % d] += weight
    corr = [sum(a*b for a, b in zip(seq, seq[lag:])) for lag in range(len(seq))]
    energies = [0]
    for f in range(1, qmax+1):
        # Pairwise Ramanujan sums; neither the class counts nor a complex DFT
        # are used to compute this expression. The lag zero appears only once.
        ds = [(d, mobius(f//d)) for d in divisors(f)]
        def ram(lag):
            return sum(d*mu for d,mu in ds if lag % d == 0)
        energies.append(corr[0]*ram(0)+2*sum(c*ram(lag) for lag,c in enumerate(corr[1:],1)))
        assert energies[-1] >= 0
    tests = 0
    for q in range(1,qmax+1):
        for y in (2,3,5,7,11,17):
            h = smooth_part(q,y)
            assert gcd(h,q//h) == 1
            removed = [f for f in divisors(q) if h % f]
            assert all(f>y for f in removed)
            lhs = sum((q*a-h*counts[h][i%h])**2 for i,a in enumerate(counts[q]))
            assert lhs == q*sum(energies[f] for f in removed)
            tests += 1
    return tests


def physical():
    N = 4096
    prime = [True]*(N+1)
    prime[:2] = [False,False]
    for p in range(2,isqrt(N)+1):
        if prime[p]:
            for j in range(p*p,N+1,p):
                prime[j] = False
    def admissible(u):
        if prime[u]:
            return True
        return any(u%r == 0 and prime[r] and prime[u//r] and r*r != u
                   and r**250>N**27 and (u//r)**100>N**51
                   for r in range(2,isqrt(u)+1))
    return [int(prime[x] and admissible(N-x)) for x in range(1024,1536)]


if __name__ == '__main__':
    seqs = [physical(), [int(n%7==1)-2*int(n%4==1) for n in range(241)],
            [1 if n%64 < 7 else 0 for n in range(300)]]
    print('physical rows:', sum(seqs[0]))
    print('projection identities:', sum(verify(s,256) for s in seqs))
