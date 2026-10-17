"""Generate the Lean instance modules (Data/Leaves*/Main) for exhaustive EFX checks.

Usage: python3 gen.py jobs.json   (writes into ./ResultsEfx/<tag>/ or )
Each job: {"tag", "V" (rows), "d" (prefix depth), "kind" ("goods"|"chores"), "per_module"}.
Prefix counts are computed with NumPy (efxcount.py) and then re-proved by the Lean kernel.
"""
import itertools, json, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from efxcount import counts_by_prefix
OUT = os.environ.get('RESULTS_EFX_OUT', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ResultsEfx'))
HDR = "import ResultsEfx.Basic\n\nset_option maxRecDepth 100000\n\nnamespace ResultsEfx\n\n"

def lst(p): return '[' + ', '.join(map(str, p)) + ']'
def pname(p): return '_'.join(map(str, p)) if p else 'root'
def vec(V): return '![' + ', '.join('![' + ', '.join(map(str, r)) + ']' for r in V) + ']'
def llist(V): return '[' + ', '.join('[' + ', '.join(map(str, r)) + ']' for r in V) + ']'

def gen(tag, V, d, kind, per_module, expected=None, A0=None):
    n = len(V); m = len(V[0]); k = m - d
    mod = f'{tag}'
    os.makedirs(f'{OUT}/{mod}', exist_ok=True)
    if kind == 'goods':
        res = counts_by_prefix(V, d, 'goods')
        Q = f'(efxGoods V{tag} {n})'
        total = sum(res.values())
    else:
        res = counts_by_prefix(V, d, 'chores', (15, 14))
        assert all(b == N for (b, o, N) in res.values()), 'not all bad'
        Q = f'(choresBad 15 14 V{tag} {n})'
        total = None
    # data
    data = HDR + f"/-- Matrix of the `{n} × {m}` instance as a function. -/\n"
    data += f"def M{tag} : Fin {n} → Fin {m} → ℕ := {vec(V)}\n\n"
    data += f"/-- The same matrix as a list of rows (for kernel evaluation). -/\n"
    data += f"def V{tag} : List (List ℕ) := {llist(V)}\n\n"
    data += f"theorem rows{tag} : RowsMatch V{tag} M{tag} := by\n  intro i; fin_cases i <;> rfl\n\n"
    data += "end ResultsEfx\n"
    open(f'{OUT}/{mod}/Data.lean', 'w').write(data)
    # leaves
    prefixes = list(itertools.product(range(n), repeat=d))
    chunks = [prefixes[i:i+per_module] for i in range(0, len(prefixes), per_module)]
    leafmods = []
    for ci, ch in enumerate(chunks):
        s = f"import ResultsEfx.{mod}.Data\n\nnamespace ResultsEfx\n\n"
        for p in ch:
            if kind == 'goods':
                s += f"theorem leaf{tag}_{pname(p)} : chunkCount {n} {k} {Q} {lst(p)} = {res[p]} := by\n  decide +kernel\n\n"
            else:
                s += f"theorem leaf{tag}_{pname(p)} : chunkAll {n} {k} {Q} {lst(p)} = true := by\n  decide +kernel\n\n"
        s += "end ResultsEfx\n"
        open(f'{OUT}/{mod}/Leaves{ci}.lean', 'w').write(s)
        leafmods.append(f'ResultsEfx.{mod}.Leaves{ci}')
    # nodes
    s = ''.join(f'import {lm}\n' for lm in leafmods) + "\nset_option linter.unusedSimpArgs false\n\nnamespace ResultsEfx\n\n"
    def cnt(p):
        return sum(v for q, v in res.items() if q[:len(p)] == tuple(p))
    simp_common = "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and"
    for L in range(d - 1, -1, -1):
        for p in itertools.product(range(n), repeat=L):
            kk = m - L
            child = (lambda a: f"leaf{tag}_{pname(p + (a,))}") if L == d - 1 else (lambda a: f"node{tag}_{pname(p + (a,))}")
            kids = ', '.join(child(a) for a in range(n))
            rng = f"rw [show List.range {n} = {lst(range(n))} from rfl]"
            if kind == 'goods':
                s += f"theorem node{tag}_{pname(p)} : chunkCount {n} {kk} {Q} {lst(p)} = {cnt(p)} := by\n"
                s += f"  refine (chunkCount_succ {Q} {kk-1} {lst(p)}).trans ?_\n  {rng}\n"
            else:
                s += f"theorem node{tag}_{pname(p)} : chunkAll {n} {kk} {Q} {lst(p)} = true := by\n"
                s += f"  refine (chunkAll_succ {Q} {kk-1} {lst(p)}).trans ?_\n  {rng}\n"
            s += f"  (simp only [{simp_common}, {kids}]) <;> omega\n\n"
    if kind == 'goods':
        s += f"/-- The `{n} × {m}` instance has exactly {total} EFX₀ allocations (out of {n}^{m}). -/\n"
        s += f"theorem efx0_count_{tag} : (Finset.univ.filter (IsEFX0 M{tag})).card = {total} := by\n"
        s += f"  rw [card_filter_eq_countP _ {Q} (fun A => (efxGoods_iff M{tag} V{tag} rows{tag} A).symm),\n    ← chunkCount_nil]\n  exact node{tag}_root\n\n"
        s += f"theorem pos_{tag} : ∀ i g, 0 < M{tag} i g := by decide\n\n"
    else:
        s += f"theorem all_bad_{tag} : (codes {n} {m}).all {Q} = true := by\n  rw [← chunkAll_nil]; exact node{tag}_root\n\n"
    s += "end ResultsEfx\n"
    open(f'{OUT}/{mod}/Main.lean', 'w').write(s)
    print(tag, 'total', total, 'leaves', len(prefixes), 'modules', len(leafmods))

if __name__ == '__main__':
    import argparse
    W = json.load(open(sys.argv[1]))
    for item in W:
        gen(item['tag'], item['V'], item['d'], item['kind'], item['per_module'])
