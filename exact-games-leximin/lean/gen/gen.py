import sys, json
from fractions import Fraction as F
from itertools import combinations

def subsets(n):
    for k in range(1, n+1):
        for c in combinations(range(n), k):
            yield c

def lset(c):
    return "{" + ", ".join(map(str, c)) + "}"

def lvec(v):
    def f(x):
        x = F(x)
        if x.denominator == 1: return str(x.numerator)
        return f"{x.numerator}/{x.denominator}"
    return "![" + ", ".join(f(x) for x in v) + "]"

def stage_proof(name, n, val, psi):
    sumlem = {5: "Fin.sum_univ_five", 6: "Fin.sum_univ_six"}[n]
    levels = sorted(set(F(x) for x in psi))
    P = f"{name}ψ"; PQ = f"{name}ψq"; G = f"{name}"
    out = []
    for i in range(n):
        out.append(f"lemma {name}ψv{i} : {PQ} {i} = ({lv(psi[i])} : ℚ) := by decide +kernel")
    out.append("")
    out.append(f"theorem {name}_lmin : IsLmin {G} {P} := by")
    out.append(f"  apply staged (mem_core_cast {PQ} (by decide +kernel))")
    out.append(f"  apply stagedHyp_of_levels [{', '.join(lv(l) for l in levels)}]")
    out.append(f"  · intro μ hμ x hx hlow hup")
    tot = val[tuple(range(n))]
    out.append(f"    have cN : ∑ i, x i = (({lv(tot)} : ℚ) : ℝ) := core_eff hx (by decide +kernel)")
    out.append(f"    simp only [{sumlem}] at cN; norm_num at cN")
    k = 0
    for c in subsets(n):
        if len(c) == n: continue
        w = val[c]
        if len(c) > 1 and w == 0: continue
        expr = " + ".join(f"x {i}" for i in c)
        out.append(f"    have c{k} : ({lv(w)} : ℝ) ≤ {expr} := by")
        out.append(f"      have h := core_fact hx {lset(c)} (q := {lv(w)}) (by decide +kernel); simp at h; linarith")
        k += 1
    out.append(f"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ")
    out.append(f"    rcases hμ with {' | '.join(['rfl']*len(levels))}")
    for mu in levels:
        out.append(f"    · -- level {lv(mu)}")
        for i in range(n):
            if F(psi[i]) < mu:
                out.append(f"      have e{i} : x {i} = ({lv(psi[i])} : ℝ) := by")
                out.append(f"        rw [hlow {i} (by simp only [{P}, {name}ψv{i}]; norm_num)]; simp only [{P}, {name}ψv{i}]; norm_num")
            else:
                out.append(f"      have g{i} : ({lv(mu)} : ℝ) ≤ x {i} := hup {i} (by simp only [{P}, {name}ψv{i}]; norm_num)")
        out.append(f"      refine forall_fin{n} {' '.join(['?_']*n)}")
        for i in range(n):
            if F(psi[i]) == mu:
                out.append(f"      · intro _; linarith")
            else:
                out.append(f"      · intro hi; simp only [{P}, {name}ψv{i}] at hi; norm_num at hi")
    out.append(f"  · refine forall_fin{n} {' '.join(['?_']*n)} <;> simp only [{P}, {' ,'.join(name+'ψv'+str(i) for i in range(n))}] <;> norm_num")
    return "\n".join(out)

def lv(x):
    x = F(x)
    if x.denominator == 1: return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"

def envelope_example(name, doc, Gs, psi):
    n = len(psi); k = len(Gs)
    val = {}
    for c in subsets(n):
        val[c] = min(sum(F(g[i]) for i in c) for g in Gs)
    tau = sum(F(x) for x in Gs[0])
    assert all(sum(F(x) for x in g) == tau for g in Gs)
    out = [f"/-! ### {doc} -/", ""]
    out.append(f"def {name}G : Fin {k} → Fin {n} → ℚ :=")
    out.append("  ![" + ",\n    ".join(lvec(g) for g in Gs) + "]")
    out.append(f"def {name}q : Finset (Fin {n}) → ℚ := envQ (by norm_num) {name}G")
    out.append(f"def {name} : Finset (Fin {n}) → ℝ := castGame {name}q")
    out.append(f"def {name}ψq : Fin {n} → ℚ := {lvec(psi)}")
    out.append(f"def {name}ψ : Fin {n} → ℝ := fun i => ({name}ψq i : ℝ)")
    out.append("")
    out.append(f"theorem {name}_exact : IsExact {name} :=")
    out.append(f"  envelope_exact_cast _ {name}G {lv(tau)} (by decide +kernel)")
    out.append(f"theorem {name}_zero : ZeroNormalized {name} := zeroNormalized_cast (by decide +kernel)")
    out.append(f"theorem {name}_int : IntegerValued {name} := integerValued_cast (by decide +kernel)")
    out.append(f"theorem {name}_indec : ¬ Decomposable {name} := not_decomposable_cast (by decide +kernel)")
    out.append("")
    out.append(stage_proof(name, n, val, psi))
    out.append("")
    return "\n".join(out), val

def table_example(name, doc, n, val, psi, certs):
    out = [f"/-! ### {doc} -/", ""]
    # if-chain
    out.append(f"def {name}q (S : Finset (Fin {n})) : ℚ :=")
    items = [(c, w) for c, w in val.items() if w != 0]
    for c, w in items:
        out.append(f"  if S = {lset(c)} then {lv(w)} else")
    out.append("  0")
    out.append(f"def {name} : Finset (Fin {n}) → ℝ := castGame {name}q")
    out.append(f"def {name}ψq : Fin {n} → ℚ := {lvec(psi)}")
    out.append(f"def {name}ψ : Fin {n} → ℝ := fun i => ({name}ψq i : ℝ)")
    out.append(f"/-- One core allocation attaining `v(S)`, for each coalition `S` (found by exact LP). -/")
    out.append(f"def {name}cert (S : Finset (Fin {n})) : Fin {n} → ℚ :=")
    for c, x in certs.items():
        out.append(f"  if S = {lset(c)} then {lvec(x)} else")
    out.append("  0")
    out.append(f"theorem {name}_exact : IsExact {name} := exact_of_cert {name}cert (by decide +kernel)")
    out.append(f"theorem {name}_zero : ZeroNormalized {name} := zeroNormalized_cast (by decide +kernel)")
    out.append("")
    out.append(stage_proof(name, n, val, psi))
    out.append("")
    return "\n".join(out)

if __name__ == "__main__":
    which = sys.argv[1]
    print(which)
