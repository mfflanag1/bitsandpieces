import heapq, math

def topB(ps, Bmax, checkpoints):
    # greedy: B most probable nodes of the infinite tree (root prob 1)
    heap=[(-1.0,)]
    A=0.0; out={}
    B=0
    cps=set(checkpoints)
    while B<Bmax:
        (negp,)=heapq.heappop(heap)
        p=-negp
        A+=p; B+=1
        for q in ps:
            heapq.heappush(heap,(-(p*q),))
        if B in cps:
            out[B]=A
    return out

def consts(ps):
    H=-sum(p*math.log(p) for p in ps)
    H2=sum(p*math.log(p)**2 for p in ps)
    return H,H2

for ps in [(0.7,0.3),(0.9,0.1),(0.5,0.3,0.2)]:
    H,H2=consts(ps)
    cps=[10**k for k in range(1,7)]
    res=topB(ps,10**6,cps)
    print('p=',ps,'H=%.5f H2=%.5f'%(H,H2))
    for B in cps:
        f=(math.log(B)+math.log(H))/H+H2/(2*H*H)
        print('   B=%8d  A(B)=%.5f  formula=%.5f  diff=%.5f'%(B,res[B],f,res[B]-f))

# lattice checks: fair coin, and golden-ratio source p1=1/phi, p2=1/phi^2 (L=ln phi)
phi=(1+5**0.5)/2
for ps,L in [((0.5,0.5),math.log(2)),((1/phi,1/phi**2),math.log(phi))]:
    H,H2=consts(ps)
    cps=[2**k-1 for k in range(3,20)] if ps[0]==0.5 else [10**k for k in range(1,7)]
    res=topB(ps,max(cps),cps)
    corr=math.log(math.sinh(L/2)/(L/2))/H
    print('lattice p=',ps,'H=%.5f H2=%.5f L=%.5f sinh-corr=%.5f'%(H,H2,L,corr))
    for B in cps[-6:]:
        f=(math.log(B)+math.log(H))/H+H2/(2*H*H)
        print('   B=%8d  A(B)=%.5f  nonlattice-formula=%.5f  diff=%.5f  (DRS Khodak-point correction %.5f)'%(B,res[B],f,res[B]-f,corr))
