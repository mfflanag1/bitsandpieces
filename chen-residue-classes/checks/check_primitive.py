"""Exact local constraints and a two-way census of the refined Chen rows."""
from math import gcd, isqrt, prod


def prime_table(limit):
    table = bytearray([1]) * (limit + 1)
    table[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p+1)
    return table


def valuation(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def universal(k):
    table = prime_table(k+1)
    return 2**(valuation(k, 2)+2) * prod(
        p**(1+valuation(k,p)) for p in range(3,k+2) if table[p] and k%(p-1)==0)


def local_checks():
    assert [universal(k) for k in (2,4,6)] == [24,240,504]
    primes = prime_table(31)
    for k in range(2,25,2):
        for ell in (p for p in range(2,32) if primes[p]):
            e = valuation(universal(k),ell)
            modulus = ell**(e+1)
            units = [a for a in range(1,modulus) if a%ell]
            nonroots = {a%ell for a in units if pow(a,k,modulus)!=1}
            assert all(pow(a,k,ell**e)==1%(ell**e) for a in units)
            assert all(nonroots-{n} for n in (range(ell) if ell>2 else [0]))
    for n in range(0,7200,2):
        assert any(b%8==3 and (n-b)**2%32!=1 for b in range(32))
        assert any(b%3==(1 if n%3==2 else 2) and (n-b)%3 and
                   b*b%9!=1 and (n-b)**2%9!=1 for b in range(9))
        assert any(b%5 in (2,3) and (n-b)%5 and (n-b)**2%25!=1 for b in range(25))
        min2 = any(b%8 in (3,5) and (n-b)%8 in (3,5) for b in range(8))
        min5 = any(b%5 in (2,3) and (n-b)%5 in (2,3) for b in range(5))
        assert min2 == (n%8 in (0,2,6)) and min5 == (n%5 in (0,1,4))


def census(n):
    table = prime_table(n)
    small_primes = [i for i in range(2,isqrt(n)+1) if table[i]]
    minimum = [u for u in small_primes if u**250>n**27]
    lo, hi = (n+3)//4, (n+1)//2
    min_v = next(v for v in range(1,n) if v**100>n**51)
    forward = set()
    for p in range(lo,hi):
        if not table[p]:
            continue
        q = n-p
        if table[q]:
            continue
        u = next(d for d in small_primes if q%d==0)
        v = q//u
        if u in minimum and v>=min_v and u<v and table[v]:
            forward.add((p,u,v))
    backward = {(n-u*v,u,v) for u in minimum
                for v in range(max(u+1,min_v,(n-hi)//u+1),(n-lo)//u+1)
                if table[v] and table[n-u*v]}
    assert forward == backward
    counts = [sum(gcd(u**k-1,v**k-1)==universal(k) for p,u,v in forward) for k in (2,4,6)]
    exact_three = bounded_three = clean = 0
    for p,u,v in forward:
        if gcd(u*u-1,v*v-1)!=24:
            continue
        a,b = gcd(p*p-1,u*u-1),gcd(p*p-1,v*v-1)
        exact_three += (a==24 and b==24)
        bounded_three += (240%a==0 and 240%b==0)
        if u*v%8==3 and 240%a==0 and 240%b==0:
            g = gcd(u-1,v-1)
            assert g in (2,6)
            if u*v>63:
                assert pow(2,u*v-1,u*v)!=1
            clean += 1
    prime_pairs = sum(table[p] and table[n-p] for p in range(lo,hi))
    print(n, prime_pairs, len(forward), *counts, bounded_three, exact_three, clean)
    if n==1048576:
        wheel,b=1,0
        for ell in (5,7,11):
            sign=1 if n%ell!=1 else -1
            b += wheel*((sign-b)*pow(wheel,-1,ell)%ell)
            wheel *= ell
            cell=[(p,u,v) for p,u,v in forward if (n-p)%wheel==b]
            binary=sum(table[p] and table[n-p] and (n-p)%wheel==b for p in range(lo,hi))
            minimal=sum(gcd(u*u-1,v*v-1)==24 for p,u,v in cell)
            miss=sum(gcd(gcd(u*u-1,v*v-1),wheel)==1 for p,u,v in cell)
            assert minimal<=miss
            print(f"  prescribed q={b} mod {wheel}: binary={binary}, semiprimes={len(cell)}, "
                  f"no wheel-prime in gcd={miss}, minimal gcd={minimal}")


if __name__ == "__main__":
    local_checks()
    print("N binary semiprime gcd_k2 gcd_k4 gcd_k6 mixed_divides_240 all_24 mixed_q3mod8")
    for centre in (65520,65536,65540,1048576,1048580):
        census(centre)
