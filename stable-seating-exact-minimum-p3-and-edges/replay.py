from itertools import combinations

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization (-O, -OO or PYTHONOPTIMIZE).")

def make(cycles,complete=True):
 n=sum(map(len,cycles));lists=[None]*n
 for C in cycles:
  for k,i in enumerate(C):
   top=[] if len(C)==1 else list(dict.fromkeys([C[(k+1)%len(C)],C[k-1]]))
   extra=[j for j in range(n) if j!=i and j not in top] if complete else []
   lists[i]=top+extra
 return lists
def calc(lists,cycles,label,expect_delta=False):
 n=len(lists);R=[{j:k for k,j in enumerate(row)} for row in lists]
 # null worse than every acceptable neighbor
 null=-1;rr=lambda i,j:R[i].get(j,n+1)
 allE=[(i,j) for i,j in combinations(range(n),2) if j in R[i] and i in R[j]]
 assert all(i in R[j] for i,row in enumerate(lists) for j in row)
 pred=[null]*n;succ=[null]*n
 for C in cycles:
  if len(C)>1:
   for i,x in enumerate(C):pred[x]=C[i-1];succ[x]=C[(i+1)%len(C)]
   assert all((len(C)==2 and pred[x]==succ[x]) or rr(x,succ[x])<rr(x,pred[x]) for x in C)
   assert all(pred[x] in R[x] and succ[x] in R[x] for x in C)
 assert all(not(rr(i,j)<rr(i,pred[i]) and rr(j,i)<rr(j,pred[j])) for i,j in allE)
 o=sum(len(C)%2 for C in cycles);f=sum(len(C)==1 for C in cycles)
 fixed={i for i in range(n) if pred[i]==null}
 expectedR=o-f;expectedE=(n+o)//2-f
 minE=n*n;minR=n;stable=0;bundles=0;delta_seen=False;strict_seen=False
 for mask in range(1<<len(allE)):
  E=[e for k,e in enumerate(allE) if mask>>k&1]
  N=[[]for _ in lists]
  for i,j in E:N[i].append(j);N[j].append(i)
  b=[min(N[i],key=R[i].get) if N[i] else null for i in range(n)]
  if any(rr(i,j)<rr(i,b[i]) and rr(j,i)<rr(j,b[j]) for i,j in allE):continue
  stable+=1
  U={i for i in range(n) if b[i]==null};delta=len(U-fixed)
  M={(i,j) for i,j in E if b[i]==j and b[j]==i}
  D={i for i in range(n) if rr(i,b[i])>=rr(i,pred[i])}
  reserved={tuple(sorted(C)) for C in cycles if len(C)==2 and set(C)<=D}
  assert reserved<=M
  tokens=[i for i in D if i not in fixed and not any(i in C for C in reserved)]
  assert all(i in tokens or j in tokens for i,j in M-reserved)
  assert len(M)+delta<=len(tokens)+len(reserved)<=(n-o)//2
  assert len(E)>=n-len(U)-len(M)>=(n+o)//2-f
  assert len(E)>=(n+o)//2-len(U)+delta
  minE=min(minE,len(E));delta_seen|=delta>0
  # classify path-component bundles by connected components, separately from token logic.
  remaining=set(range(n));sizes=[];valid=True
  while remaining:
   i=min(remaining);todo=[i];C={i};remaining.remove(i)
   while todo:
    x=todo.pop()
    for j in N[x]:
     if j in remaining:remaining.remove(j);C.add(j);todo.append(j)
   if len(C)>3 or sum(len(N[x]) for x in C)!=2*(len(C)-1):valid=False;break
   sizes.append(len(C))
  if valid:
   bundles+=1;r1=sizes.count(1);r3=sizes.count(3)
   assert r1+r3>=o+2*delta
   assert r3>=o-f+delta
   if r3==expectedR:assert U==fixed
   minR=min(minR,r3)
   strict_seen|=delta>0
 assert minE==expectedE and minR==expectedR
 if expect_delta:assert delta_seen and strict_seen
 print(label,n,len(allE),stable,bundles,minE,minR,delta_seen)
 return (1<<len(allE),stable,bundles)
fixtures=[]
C=[[0,1,2],[3,4,5]]
fixtures.append((make(C),C,'two-triangles-complete',False))
C=[[0,1,2,3,4]]
fixtures.append((make(C),C,'five-cycle-complete',False))
C=[[0,1,2],[3,4],[5]]
fixtures.append((make(C),C,'odd-pair-fixed-complete',False))
C=[[0,1],[2,3]];L=[[1,2,3],[2,0,3],[3,1,0],[2,1,0]]
fixtures.append((L,C,'nonfixed-isolate-penalty',True))
C=[[0,1],[2,3],[4,5],[6,7]];L2=L+[[j+4 for j in row] for row in L]
fixtures.append((L2,C,'two-nonfixed-isolates-sparse',True))
C=[[0,1,2],[3,4],[5],[6],[7]]
fixtures.append((make(C,False),C,'multiple-fixed-sparse',False))
C=[[0,1,2,3]]
fixtures.append((make(C,False),C,'even-cycle-sparse',False))
tot=[0,0,0]
for z in fixtures:
 out=calc(*z);tot=[x+y for x,y in zip(tot,out)]
print('PASS',len(fixtures),'fixed strict profiles;',tot[0],'occupied graphs;',tot[1],'stable graphs;',tot[2],'stable bundles')
