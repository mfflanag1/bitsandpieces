"""Exact replay with the Python standard library; no search or floating point."""
from itertools import combinations, permutations
from pathlib import Path
import json

V = set(range(8))
PAIRS = set(combinations(range(8), 2))
REP = {
    "C8": "01 12 23 34 45 56 67 07",
    "C6-P2": "01 12 23 34 45 05 67",
    "C5-C3": "01 12 23 34 04 56 67 57",
    "C3-C3-P2": "01 12 02 34 45 35 67",
    "C7-P1": "02 03 12 14 35 46 56",
}
def edges(s):
    return {tuple(map(int, e)) for e in s.split()}

def masks(graph):
    out = []
    for m in range(1, 255):
        vertices = [i for i in V if m >> i & 1]
        color = {i: i for i in vertices}
        for i, j in graph:
            if i in color and j in color and color[i] != color[j]:
                a, b = color[i], color[j]
                for k in vertices:
                    if color[k] == b:
                        color[k] = a
        if len(set(color.values())) == 1:
            out.append(m)
    out = set(out)
    return {s for s in out if 255 ^ s in out}

def is_int(x):
    return type(x) is int

def verify(name, graph):
    path = Path(__file__).parent / ("certificate-" + name + ".json")
    trees = json.loads(path.read_text())["trees"]
    valid = masks(graph)
    roots = {s for s in range(1, 128) if s not in valid}
    assert len(roots) == len(trees) and {s for s, _ in trees} == roots
    nodes = leaves = tight = 0
    for root, tree in trees:
        cross = [(i, j) for i in V for j in V if (root >> i ^ root >> j) & 1 and i < j]
        todo = [(tree, ())]
        while todo:
            node, trail = todo.pop()
            nodes += 1
            cut, *body = node
            if cut is not None:
                assert is_int(cut) and len(body) == 2 and cut in valid
                assert cut not in trail and (255 ^ cut) not in trail
                todo.append((body[0], trail + (cut,)))
                todo.append((body[1], trail + (255 ^ cut,)))
                continue
            assert len(body) == 1 and body[0]
            coef = [0] * 8
            total = 0
            seen = set()
            for case, weight in body[0]:
                assert is_int(case) and 0 <= case < len(trail) and case not in seen
                assert is_int(weight) and weight > 0
                seen.add(case)
                total += weight
                for i in V:
                    if trail[case] >> i & 1:
                        coef[i] += weight
            bound = min(10 * (coef[i] + coef[j]) for i, j in cross)
            assert bound >= 9 * total
            leaves += 1
            tight += bound == 9 * total
    return len(roots), nodes, leaves, tight

def permitted(comp):
    adjacent = [{j if i == k else i for i, j in comp if k in (i, j)} for k in V]
    return max(map(len, adjacent)) <= 2 and all(
        len(adjacent[i] & adjacent[j]) <= 1 for i, j in PAIRS
    )

def maximal_complements():
    # Vertices are labeled. Recursively enumerate the entire allowed class
    # by monotonically adding edges; collect its inclusion-maximal members.
    pair_order = sorted(PAIRS)
    result = set()
    def visit(start, comp):
        more = False
        for i in range(start, 28):
            edge = pair_order[i]
            new = comp | {edge}
            if permitted(new):
                more = True
                visit(i + 1, new)
        if not more and not any(permitted(comp | {edge}) for edge in PAIRS - comp):
            result.add(frozenset(comp))
    visit(0, frozenset())
    return result

def run():
    totals = [0] * 4
    expected = set()
    for name, code in REP.items():
        comp = edges(code)
        assert permitted(comp)
        for p in permutations(range(8)):
            expected.add(frozenset(tuple(sorted((p[i],p[j]))) for i,j in comp))
        result = verify(name, PAIRS - comp)
        print(name, result)
        totals = [x+y for x,y in zip(totals,result)]
    actual = maximal_complements()
    assert actual == expected
    assert totals == [66,66232,33149,29014]
    print(f"{len(actual)} labeled maximal complements, all represented")
    print("Total roots, nodes, leaves, tight leaves:", totals)

if __name__ == "__main__":
    run()
