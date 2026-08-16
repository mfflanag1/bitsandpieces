"""Self-tests for verifier.py.

(a) Controlled instances with hand-computed tau and nu.
(b) Cross-check SAT vs ILP vs brute force.
(c) Literature validation: the Cornuejols-Guenin extremal clutters F2', F3'
    (restrictions of the dicut families of their weighted counterexamples to
    the active arcs) admit NO 2 disjoint transversals though every member has
    >=2 arcs -- reproducing nu=1 < tau=2 for the WEIGHTED problem.
"""

from verifier import (Digraph, min_dicut, all_dicuts, pack_exists,
                      pack_exists_ilp, pack_bruteforce, nu, extract_packing,
                      is_dijoin)

PASS, FAIL = "PASS", "FAIL"
results = []

def check(name, cond):
    results.append((name, cond))
    print(f"[{PASS if cond else FAIL}] {name}")


# --- (a) controlled instances -------------------------------------------------

# Directed path 0->1->2 : two disjoint dicuts, tau=1, nu=1.
P = Digraph(3, [(0, 1), (1, 2)])
tau, _ = min_dicut(P)
check("path P3: tau==1", tau == 1)
check("path P3: nu==1", nu(P) == 1)
check("path P3: two dicuts", len(all_dicuts(P)) == 2)

# Directed 3-cycle: strongly connected, no dicut, tau=inf, nu=inf.
C = Digraph(3, [(0, 1), (1, 2), (2, 0)])
check("cycle C3: no dicuts", len(all_dicuts(C)) == 0)
check("cycle C3: tau==inf", min_dicut(C)[0] == float('inf'))

# Two parallel arcs 0=>1 : single dicut of size 2, nu=2.
Par2 = Digraph(2, [(0, 1), (0, 1)])
check("2 parallel: tau==2", min_dicut(Par2)[0] == 2)
check("2 parallel: nu==2", nu(Par2) == 2)

# Three parallel arcs: tau=3, nu=3 (tests packing at k=3).
Par3 = Digraph(2, [(0, 1), (0, 1), (0, 1)])
check("3 parallel: tau==3", min_dicut(Par3)[0] == 3)
check("3 parallel: nu==3", nu(Par3) == 3)

# Path with each arc doubled: 0=>1=>2. Dicuts {two arcs 0-1}, {two arcs 1-2}.
# tau=2. A dijoin needs one arc from each dicut. Two disjoint dijoins exist:
# J0={a01_0, a12_0}, J1={a01_1, a12_1}. nu=2.
DblP = Digraph(3, [(0, 1), (0, 1), (1, 2), (1, 2)])
check("doubled path: tau==2", min_dicut(DblP)[0] == 2)
check("doubled path: nu==2", nu(DblP) == 2)

# A small DAG diamond: 0->1,0->2,1->3,2->3. Sources: {0},{0,1},{0,2},{0,1,2}.
# dicuts: {0->1,0->2}, {0->2,1->3}, {0->1,2->3}, {1->3,2->3}. tau=2.
# nu should be 2 (folklore tau=2 theorem).
Diam = Digraph(4, [(0, 1), (0, 2), (1, 3), (2, 3)])
tau, _ = min_dicut(Diam)
check("diamond: tau==2", tau == 2)
check("diamond: nu==2 (tau=2 folklore)", nu(Diam) == 2)

# --- (b) cross-check SAT vs ILP vs brute on the above -------------------------

for name, D, kfail, kok in [
    ("path", P, 2, 1),
    ("2parallel", Par2, 3, 2),
    ("3parallel", Par3, 4, 3),
    ("doubledpath", DblP, 3, 2),
    ("diamond", Diam, 3, 2),
]:
    dc = all_dicuts(D)
    s_ok = pack_exists(D, kok, dc)
    i_ok = pack_exists_ilp(D, kok, dc)
    b_ok = pack_bruteforce(D, kok, dc)
    s_no = pack_exists(D, kfail, dc)
    i_no = pack_exists_ilp(D, kfail, dc)
    b_no = pack_bruteforce(D, kfail, dc)
    check(f"{name}: SAT==ILP==brute at k_ok",
          s_ok == i_ok == b_ok == True)
    check(f"{name}: SAT==ILP==brute at k_fail",
          s_no == i_no == b_no == False)

# verify extracted packings really are dijoins
for name, D, kok in [("doubledpath", DblP, 2), ("diamond", Diam, 2)]:
    Js = extract_packing(D, kok)
    ok = Js is not None and all(is_dijoin(D, J) for J in Js)
    # disjointness
    seen = set()
    disj = True
    for J in (Js or []):
        if seen & J:
            disj = False
        seen |= J
    check(f"{name}: extracted packing valid & disjoint", ok and disj)


# --- (c) literature validation: Cornuejols-Guenin extremal clutters -----------
# Restricted dicut families over active arcs (0-indexed).  These are the exact
# families used in the CG "A note on dijoins" non-packing proofs.

def clutter_pack(m, dicuts, k):
    """Packing check on an explicit clutter (m unit 'arcs', given dicuts)."""
    D = Digraph(2, [(0, 1)] * m)  # dummy; dicuts passed explicitly
    return pack_exists(D, k, [frozenset(c) for c in dicuts])

# Schrijver D1 active structure: 9 arcs a..i = 0..8, three paths (0,1,2),
# (3,4,5),(6,7,8); the four critical cuts pick one arc per path in the
# special-join pattern.  We instead validate via the special joins directly:
# each of the 4 special joins is a transversal, and CG prove no 2 disjoint.
# D1 critical cuts (from Fig 7, one arc from each active path, "middle vs
# outer" alternation giving 4 combos):
D1_cuts = [
    {1, 4, 7},        # all three middles' complementary? -> use documented crit cuts
]
# We rely on D2, D3 whose full restricted families are given explicitly in text.

D2_cuts = [
    {0, 1}, {1, 2}, {2, 3}, {6, 7}, {7, 8}, {8, 9},
    {2, 4, 6}, {1, 4, 9}, {0, 5, 7}, {3, 5, 8},
]
check("CG D2: every dicut has >=2 arcs (tau>=2)",
      all(len(c) >= 2 for c in D2_cuts))
check("CG D2: nu_restricted == 1 (no 2 disjoint transversals)",
      clutter_pack(10, D2_cuts, 2) is False)
check("CG D2: 1 transversal exists",
      clutter_pack(10, D2_cuts, 1) is True)

D3_cuts = [
    {0, 1}, {1, 2}, {7, 8}, {8, 9}, {9, 10},
    {0, 5, 7}, {1, 3, 10}, {4, 5}, {3, 4}, {2, 6, 8}, {1, 4, 9}, {5, 6},
]
check("CG D3: every dicut has >=2 arcs (tau>=2)",
      all(len(c) >= 2 for c in D3_cuts))
check("CG D3: nu_restricted == 1 (no 2 disjoint transversals)",
      clutter_pack(11, D3_cuts, 2) is False)
check("CG D3: 1 transversal exists",
      clutter_pack(11, D3_cuts, 1) is True)

# Independent ILP confirmation of the key non-packing facts
def clutter_pack_ilp(m, dicuts, k):
    D = Digraph(2, [(0, 1)] * m)
    return pack_exists_ilp(D, k, [frozenset(c) for c in dicuts])

check("CG D2: ILP agrees nu_restricted<2", clutter_pack_ilp(10, D2_cuts, 2) is False)
check("CG D3: ILP agrees nu_restricted<2", clutter_pack_ilp(11, D3_cuts, 2) is False)


# --- summary ------------------------------------------------------------------
print("\n" + "=" * 50)
npass = sum(1 for _, c in results if c)
print(f"{npass}/{len(results)} checks passed")
if npass != len(results):
    print("FAILURES:")
    for name, c in results:
        if not c:
            print("  -", name)
