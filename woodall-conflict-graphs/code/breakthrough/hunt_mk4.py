import sys, itertools, random
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general/rank4')
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/breakthrough')
from m1build_fixed import build_M1
from matroid import Matroid, is_sbo
import catalog as C
from verify_step0 import is_tau3, is_weakly_connected

def gen(nact, s3, seed, core, bias):
    rng=random.Random(seed); nsrc=nact+s3
    deg_t={u:(4 if u<nact else 3) for u in range(nsrc)}; t=(nact+s3)+ (nact//3)  # sinks=sources+disc, disc=nact/3
    # disc = nact/3 ; sinks = sources + disc = nsrc + nact//3
    disc=nact//3; t=nsrc+disc
    fav=[tuple(sorted(c)) for c in itertools.combinations(core,3)]
    for _ in range(300):
        deg={u:0 for u in range(nsrc)}; sinks=[]; ok=True
        for _s in range(t):
            pk=None
            for _try in range(400):
                nb=rng.choice(fav) if (fav and rng.random()<bias) else tuple(sorted(rng.sample(range(nsrc),3)))
                if all(deg[u]<deg_t[u] for u in nb): pk=nb;break
            if pk is None: ok=False;break
            for u in pk: deg[u]+=1
            sinks.append(pk)
        if ok and all(deg[u]==deg_t[u] for u in range(nsrc)):
            arcs=[];sid=nsrc
            for nb in sinks:
                for u in nb: arcs.append((u,sid))
                sid+=1
            return nsrc,arcs
    return None

best_c3=0; found_mk4=0; found_nonsbo=0; tested=0
import time; t0=time.time()
for s in range(200000):
    if time.time()-t0>300: break
    # rho=3 (nact=9) mostly; vary core size small, high bias, some s3
    nact=9; s3=random.Random(s).choice([0,0,1,2]); core=random.Random(s*3+1).sample(range(9), random.Random(s).choice([4,5,6]))
    g=gen(nact,s3,s,core, random.Random(s).choice([0.7,0.85,0.95]))
    if g is None: continue
    nsrc,arcs=g
    if not is_weakly_connected(nsrc,arcs) or not is_tau3(nsrc,arcs): continue
    M,active,dV=build_M1(nsrc,arcs)
    if M is None or M.r!=3 or len(M.ground)!=9: continue
    tested+=1
    c3=dict(C.circuit_sizes(M)).get(3,0)
    if c3>best_c3:
        best_c3=c3
    if C.has_MK4_minor(M):
        found_mk4+=1
        print('*** M(K4) MINOR realizable rho3 M1! nbases',len(M.bases),'c3',c3,'arcs',arcs, flush=True)
        if found_mk4<=2:
            print('    SBO?',is_sbo(M), flush=True)
    if tested%3000==0:
        print('tested',tested,'best_#3circuits',best_c3,'mk4',found_mk4,'t',int(time.time()-t0), flush=True)
print('DONE tested',tested,'max 3-circuits',best_c3,'M(K4) found',found_mk4)
