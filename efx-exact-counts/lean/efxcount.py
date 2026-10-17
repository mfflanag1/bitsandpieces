import itertools, sys, json
import numpy as np
def counts_by_prefix(V, d, kind='goods', pq=None):
    """Return dict prefix(tuple)->count of EFX0 (goods) completions / or for chores 'bad' all."""
    n=len(V); m=len(V[0]); V=np.array(V,dtype=np.int64)
    res={}
    for pre in itertools.product(range(n), repeat=d):
        k=m-d
        rest=np.array(list(itertools.product(range(n), repeat=k)),dtype=np.int64).reshape(-1,k) if k>0 else np.zeros((1,0),dtype=np.int64)
        N=rest.shape[0]
        own=np.concatenate([np.tile(np.array(pre,dtype=np.int64),(N,1)), rest],axis=1)  # N x m
        # S[a, i, j] = value of agent i for bundle j
        onehot=(own[:,:,None]==np.arange(n)[None,None,:])  # N x m x n
        S=np.einsum('ig,agj->aij',V,onehot.astype(np.int64))
        if kind=='goods':
            # min over g in bundle j of V[i,g]
            big=10**12
            vals=np.where(onehot[:,None,:,:], V[None,:,:,None], big)  # N x i x g x j
            mn=vals.min(axis=2)  # N x i x j
            ok=np.ones(N,dtype=bool)
            for i in range(n):
                for j in range(n):
                    if i==j: continue
                    empty = mn[:,i,j]==big
                    ok &= empty | (S[:,i,j] <= S[:,i,i] + mn[:,i,j])
            res[pre]=int(ok.sum())
        else:
            p,q=pq
            big=10**12
            bad=np.zeros(N,dtype=bool); okk=np.ones(N,dtype=bool)
            for i in range(n):
                for j in range(n):
                    if i==j: continue
                    for g in range(m):
                        ing = own[:,g]==i
                        r = S[:,i,i]-V[i,g]
                        bad |= ing & (r>0) & (p*S[:,i,j] <= q*r)
                        okk &= (~ing) | (q*r <= p*S[:,i,j])
            res[pre]=(int(bad.sum()), int(okk.sum()), N)
    return res
if __name__=='__main__':
    V=json.loads(sys.argv[1]); d=int(sys.argv[2])
    r=counts_by_prefix(V,d)
    print(sum(r.values()), {k:v for k,v in r.items() if v})
