# Validate build_M1 can produce a non-SBO (M(K4)-restriction) M1 at rank 3 (D27-type),
# scanning with larger inactive structure (s3 up to 6) than before.
import sys, itertools, random, time
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/general'); sys.path.insert(0,'.')
from matroid import is_sbo
from m1build import build_M1
from structured import sinks_to_arcs, has_MK4_minor
def gen(seed):
    rng=random.Random(seed); s3=rng.choice([0,1,2,3,4,5,6]); nsrc=9+s3
    deg_t={u:(4 if u<9 else 3) for u in range(nsrc)}; t=12+s3
    core=rng.sample(range(nsrc), rng.choice([4,5,6,7]))
    allc=[tuple(sorted(c)) for c in itertools.combinations(core,3)]
    pool=rng.sample(allc,min(rng.choice([3,4,5,6,8]),len(allc))) if allc else []
    bias=rng.choice([0.6,0.75,0.9,0.97])
    for _ in range(400):
        deg={u:0 for u in range(nsrc)}; sinks=[]; ok=True
        for _s in range(t):
            picked=None
            for _try in range(300):
                nb=(rng.choice(pool) if pool and rng.random()<bias else tuple(sorted(rng.sample(range(nsrc),3))))
                if all(deg[u]<deg_t[u] for u in nb): picked=nb; break
            if picked is None: ok=False; break
            for u in picked: deg[u]+=1
            sinks.append(picked)
        if ok and all(deg[u]==deg_t[u] for u in range(nsrc)): return nsrc,sinks
    return None
t0=time.time(); tested=0; nonunif=0
for k in range(40000):
    if time.time()-t0>1200: print('[budget]',k); break
    g=gen(k)
    if g is None: continue
    nsrc,sinks=g; arcs=sinks_to_arcs(nsrc,sinks)[1]
    M,a,dV=build_M1(nsrc,arcs)
    if M is None or M.r!=3 or len(M.ground)!=9: continue
    tested+=1
    if len(M.bases)!=84: nonunif+=1  # C(9,3)=84 uniform
    if not is_sbo(M):
        print('*** NON-SBO rank-3 M1 FOUND k=%d nsrc=%d nb=%d MK4minor=%s'%(k,nsrc,len(M.bases),has_MK4_minor(M)),flush=True)
        import pickle; pickle.dump((nsrc,sinks),open('nonsbo_rank3.pkl','wb'))
        break
    if k%3000==0: print('[%d] tested=%d nonuniform=%d (%ds)'%(k,tested,nonunif,time.time()-t0),flush=True)
else:
    print('scan done: tested=%d nonuniform=%d NO non-SBO rank-3 M1 found (%ds)'%(tested,nonunif,time.time()-t0))
