#!/usr/bin/env python3
"""Proof checker for all real valuations, using only Python's standard library."""
import itertools
import json
from fractions import Fraction
from pathlib import Path

def require(condition, message):
    if not condition:
        raise ValueError(message)

V = frozenset(range(8))
F = (1 << 8) - 1
E = {frozenset(map(int, word)) for word in
     "04 05 06 07 13 15 16 17 23 24 26 27 36 37 45 47 57 67".split()}

def vertices(mask):
    return frozenset(i for i in V if mask & (1 << i))

def induces_connected(S):
    if not S:
        return False
    reached = {next(iter(S))}
    while True:
        extend = {y for y in S - reached if any(frozenset((x, y)) in E for x in reached)}
        if not extend:
            return reached == S
        reached.update(extend)

S = {m: vertices(m) for m in range(1, F)}
P = {m for m in S if induces_connected(S[m]) and induces_connected(V - S[m])}
C = {m for m in P if m & 1}
D = {m for m in S.keys() - P if m & 1}

def witness(u):
    return (max(min(sum(u[i] for i in X), sum(u[i] for i in V-X)) for X in S.values()),
            max(min(sum(u[i] for i in S[m]), sum(u[i] for i in V-S[m])) for m in P))
require(witness((5,5,5,1,1,1,12,0)) == (15, 13), 'original lower witness')
terminals = [(set(A),set(B)) for A in itertools.combinations(V,2) for B in
             itertools.combinations(V-set(A),3)]
require(len(terminals) == 560, 'terminal count')
for A, B in terminals:
    require(any(A <= S[m] and B <= V-S[m] for m in P), 'failed linkedness')
require(not any({0,1} <= S[m] and {2,5,6,7} <= V-S[m] for m in P), 'nonlinked witness')

def reject_dual(terms, a, signs):
    require(bool(terms), 'empty certificate')
    cover = {i: Fraction() for i in V}
    total = Fraction()
    for m, num, den in terms:
        require(type(m) is int and m in signs, 'invalid leaf orientation')
        require(type(num) is int and type(den) is int and num > 0 and den > 0, 'invalid rational')
        z = Fraction(num, den)
        total += z
        for i in S[m]:
            cover[i] += z
    require(total == 1, 'weights must sum to one')
    minimum = min(cover[i] for i in S[a]) + min(cover[i] for i in V-S[a])
    require(15 * minimum >= 13, 'coverage too small')
    return minimum

stats = {'nodes': 0, 'leaves': 0, 'depth': 0, 'tight': 0}
def visit(node, a, signs, depth):
    stats['nodes'] += 1
    stats['depth'] = max(stats['depth'], depth)
    if set(node) == {'dual'}:
        stats['leaves'] += 1
        minimum = reject_dual(node['dual'], a, signs)
        stats['tight'] += int(minimum == Fraction(13,15))
        return
    require(set(node) == {'branch','children'}, 'incomplete node')
    m = node['branch']
    require(m in C and m not in signs and F^m not in signs, 'invalid branch cut')
    left, right = node['children']
    visit(left, a, signs | {m}, depth+1)
    visit(right, a, signs | {F^m}, depth+1)

cert = json.loads(Path(__file__).with_name('certificate.json').read_text())
require(set(cert) == {str(m) for m in D}, 'a disconnected unrestricted split is missing')
for m in sorted(D):
    visit(cert[str(m)], m, set(), 0)
print('all real valuations covered;', len(C), 'connected cuts;', len(D),
      'disconnected cuts;', stats)
print('original witness: MMS = 15; connected MMS = 13; (2,3)-linked, not (2,4)-linked')
