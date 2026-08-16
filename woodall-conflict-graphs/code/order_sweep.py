"""
Sweep all tau=3 DAGs n<=NMAX; for each size-3 conflict graph, test every
candidate lattice-derived vertex order for the perfect-order property.
Report which orders are perfect on EVERY instance (candidate theorems).
Also brute-force-test perfect ORDERABILITY (some order works) on each graph to
confirm the class is exactly 'perfectly orderable' or larger.
"""
import sys, itertools
from collections import Counter
from verifier import Digraph
from dag_order import conflict_with_order_data, is_perfect_order, candidate_orders


def brute_perfectly_orderable(V, adj, cap=8):
    Vl = list(V)
    if len(Vl) > cap:
        return None  # skip, too big
    for perm in itertools.permutations(Vl):
        rank = {v: i for i, v in enumerate(perm)}
        ok, _ = is_perfect_order(V, adj, rank)
        if ok:
            return True
    return False


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    brutecap = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    order_fail = Counter()
    order_total = 0
    instances = 0
    po_true = po_false = po_skip = 0
    names = None
    for n in range(4, nmax + 1):
        slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        S = len(slots)
        for mask in range(1 << S):
            arcs = [slots[k] for k in range(S) if (mask >> k) & 1]
            if len(arcs) < 3:
                continue
            D = Digraph(n, arcs)
            info = conflict_with_order_data(D)
            if info is None:
                continue
            instances += 1
            V, adj = info["V"], info["adj"]
            orders = candidate_orders(info)
            if names is None:
                names = list(orders)
            for nm in names:
                ok, _ = is_perfect_order(V, adj, orders[nm])
                if not ok:
                    order_fail[nm] += 1
            if brutecap:
                r = brute_perfectly_orderable(V, adj, brutecap)
                if r is True: po_true += 1
                elif r is False: po_false += 1
                else: po_skip += 1
    print(f"instances (conflict graphs, >=4 verts) n<=%d: {instances}" % nmax)
    print(f"\ncandidate order -> #instances where it is NOT a perfect order:")
    for nm in names:
        flag = "  <== PERFECT ON ALL" if order_fail[nm] == 0 else ""
        print(f"  {nm:16} fails {order_fail[nm]:>6}{flag}")
    if brutecap:
        print(f"\nperfect-orderability brute (cap {brutecap} verts): "
              f"orderable={po_true} NOT-orderable={po_false} skipped(too big)={po_skip}")


if __name__ == "__main__":
    main()
