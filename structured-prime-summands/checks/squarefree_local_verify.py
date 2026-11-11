#!/usr/bin/env python3
"""Independent exact finite checks of squarefree-shift local factors.

This does not check analytic asymptotics, exceptional zeros, or a Goldbach proof.
It enumerates ordinary integer residue pairs, independently of the note's CRT
derivation, and checks every target residue, not selected numerical examples.
"""

from fractions import Fraction
import hashlib
import json


def primes_through(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions for this verifier")
    checks = 0
    rows = []
    for p in primes_through(31):
        if p == 2:
            continue
        chi = legendre(-1, p)
        hist_p = [0] * p
        for x in range(1, p):
            for y in range(1, p):
                norm = (x*x + 4*y*y) % p
                if norm:
                    hist_p[norm] += 1
        d_p = (p - 1) * (p - chi - 2)
        assert sum(hist_p) == d_p
        checks += 1
        for h in range(p):
            r_p = 0 if h == 0 else p - chi - 2 - 2*legendre(h, p)
            assert hist_p[h] == r_p
            checks += 1

        # Direct lift enumeration, rather than assuming the smooth-root lemma.
        modulus = p*p
        hist_p2 = [0] * modulus
        for x in range(modulus):
            if x % p == 0:
                continue
            for y in range(modulus):
                if y % p == 0:
                    continue
                norm = (x*x + 4*y*y) % modulus
                if norm % p:
                    hist_p2[norm] += 1
        assert sum(hist_p2) == p*p*d_p
        checks += 1
        for h in range(modulus):
            assert hist_p2[h] == p*hist_p[h % p]
            rho = Fraction(hist_p2[h], p*p*d_p)
            formula = Fraction(hist_p[h % p], p*d_p)
            assert rho == formula
            assert 0 <= rho < 1
            if p >= 5:
                assert rho <= Fraction(4, p*p)
            if p >= 7:
                assert rho <= Fraction(2, p*p)
            checks += 3 + (p >= 5) + (p >= 7)
        rows.append({"p": p, "D": d_p,
                     "rho_successor": str(Fraction(hist_p2[-2], p*p*d_p)),
                     "rho_max": str(Fraction(max(hist_p2), p*p*d_p))})

    by_p = {row["p"]: row for row in rows}
    assert by_p[3]["rho_successor"] == "0"
    assert by_p[5]["rho_successor"] == "1/10"
    assert by_p[7]["rho_successor"] == "2/63"
    assert by_p[3]["rho_max"] == "1/3"
    checks += 4

    # A zero local density in the norm-unit model does not exclude the actual
    # nonunit prime norm r=p. Its finite/global debit must remain in the proof.
    p = 41
    prime_norm = 5*5 + 4*2*2
    centre = prime_norm + p*p
    assert prime_norm == p and centre == 1722
    assert centre % p == 0 and (centre-prime_norm) % (p*p) == 0
    checks += 2

    for h in range(0, 32, 2):
        for x in range(1, 16, 2):
            for y in range(1, 16, 2):
                assert (h - x*x - 4*y*y) % 2 == 1
                assert (x*x + 4*y*y + 2) % 2 == 1
                checks += 2

    payload = {"scope": "finite local algebra only", "checks": checks,
               "rows": rows}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    print(json.dumps(payload, indent=2))
    print("payload_sha256=" + hashlib.sha256(encoded.encode()).hexdigest())


if __name__ == "__main__":
    main()
