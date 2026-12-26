// Replay with Node: node op68-nine-vertex-exact-replay.js 9
// The LP proposes branches and weights. The independent BigInt replay verifies them.
function lp(A,b,c){
 const eps=1e-8,m=b.length,n=c.length;
 const B=Array(m),N=Array(n+1),D=Array.from({length:m+2},()=>new Float64Array(n+2));
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)D[i][j]=A[i][j];
 for(let i=0;i<m;i++){B[i]=n+i;D[i][n]=-1;D[i][n+1]=b[i]}
 for(let j=0;j<n;j++){N[j]=j;D[m][j]=-c[j]}
 N[n]=-1;D[m+1][n]=1;
 function pivot(r,s){
  const inv=1/D[r][s];
  for(let i=0;i<m+2;i++)if(i!==r)for(let j=0;j<n+2;j++)if(j!==s)D[i][j]-=D[r][j]*D[i][s]*inv;
  for(let j=0;j<n+2;j++)if(j!==s)D[r][j]*=inv;
  for(let i=0;i<m+2;i++)if(i!==r)D[i][s]*=-inv;
  D[r][s]=inv;[B[r],N[s]]=[N[s],B[r]];
 }
 function simplex(phase){
  const x=phase===1?m+1:m;
  for(let it=0;it<20000;it++){
   let s=-1,r=-1;
   for(let j=0;j<=n;j++)if(!(phase===2&&N[j]===-1))if(s===-1||D[x][j]<D[x][s]-eps||(Math.abs(D[x][j]-D[x][s])<=eps&&N[j]<N[s]))s=j;
   if(D[x][s]>=-eps)return true;
   for(let i=0;i<m;i++)if(D[i][s]>eps){
    if(r===-1)r=i;
    else {const f=D[i][n+1]/D[i][s],g=D[r][n+1]/D[r][s];if(f<g-eps||(Math.abs(f-g)<=eps&&B[i]<B[r]))r=i}
   }
   if(r===-1)return false;
   pivot(r,s);
  }
  throw Error('pivot timeout')
 }
 let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-eps){
  pivot(r,n);
  if(!simplex(1)||Math.abs(D[m+1][n+1])>eps)return null;
  r=B.indexOf(-1);
  if(r!==-1){let s=-1;for(let j=0;j<=n;j++)if(Math.abs(D[r][j])>eps&&(s===-1||N[j]<N[s]))s=j;if(s!==-1)pivot(r,s)}
 }
 if(!simplex(2))throw Error('unbounded');
 const x=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)x[B[i]]=D[i][n+1];
 return [D[m][n+1],x];
}

const N0=+process.argv[2], R=(1<<N0)-1, V=Array.from({length:N0},(_,i)=>i), bit=(s,i)=>s>>i&1, vec=Array.from({length:R+1},(_,s)=>V.map(i=>bit(s,i)));const M=process.argv[3]?+process.argv[3]:2*(N0-3), T=process.argv[4]?+process.argv[4]:M-1;
function cutsFromMissing(missing){
 const a=Array.from({length:N0},(_,i)=>R^(1<<i));
 for(const [i,j] of missing){a[i]^=1<<j;a[j]^=1<<i}
 const conn=s=>{let seen=0,t=s&-s;while(t){seen|=t;let n=0;for(const i of V)if(bit(t,i))n|=a[i];t=n&s&~seen}return seen===s}
 return Array.from({length:R>>1},(_,i)=>i+1).filter(s=>conn(s)&&conn(R^s))
}

function orbitIndex(cycles,p,e){
 const perm=[], I=()=>V.slice();let j=0;const blocks=[];
 for(const c of cycles){blocks.push([j,c]);const rot=I(),ref=I();
 for(let i=0;i<c;i++){rot[j+i]=j+(i+1)%c;ref[j+i]=j+(c-i)%c;}
 perm.push(rot,ref);j+=c;}
 if(p>1){const f=I();for(let i=0;i<p;i++)f[j+i]=j+p-1-i;perm.push(f);}
 for(let a=1;a<blocks.length;a++)if(blocks[a-1][1]===blocks[a][1]){
  const [i,n]=blocks[a-1],[j]=blocks[a],s=I();for(let k=0;k<n;k++){s[i+k]=j+k;s[j+k]=i+k;}perm.push(s);
 }
 const bad=(i,j)=>e.some(([a,b])=>Math.min(i,j)===a&&Math.max(i,j)===b);
 for(const f of perm){
  if(new Set(f).size!==N0)throw Error('not bijective');
  for(const i of V)for(const j of V)if(bad(i,j)!==bad(f[i],f[j]))throw Error('not automorphism');
 }
 const reps=Array(R+1).fill(0);
 for(let r=1;r<=R>>1;r++)if(!reps[r]){
  const seen=new Set([r]);
  for(const s of seen)for(const f of perm){
    const t=V.reduce((m,i)=>m|(bit(s,i)<<f[i]),0);seen.add(Math.min(t,R-t));
  }
  for(const s of seen)reps[s]=r;
 }
 return reps;
}
let orb;
class LowerWitness extends Error {}
function gen(missing){
const cuts=cutsFromMissing(missing), roots=Array.from({length:R>>1},(_,i)=>i+1).filter(s=>!cuts.includes(s)&&orb[s]===s);
let nodes=0,leaves=0,maxdepth=0,largeDenom=0;
const obj=Array(N0+1).fill(0);obj[N0]=1;
const trees=roots.map(root=>{
 const pairs=V.flatMap(i=>V.flatMap(j=>bit(root,i)&&!bit(root,j)?[[i,j]]:[])), rows=[vec[root],vec[R^root]];
 const clamp=rows.flatMap(r=>[[...r,0],[...r.map(x=>-x),0]]);
 function cert(path){
  const a=pairs.map(([i,j])=>path.map(s=>-bit(s,i)-bit(s,j))), unit=path.map(()=>1);
  const out=lp([...a,unit,unit.map(x=>-x)],[...pairs.map(()=>-T/M),1,-1],path.map(()=>0));
  if(!out)throw Error('no dual '+JSON.stringify({path,root}));
  const xs=out[1];
  for(let d=1;d<=20000;d++){
   const z=xs.map(x=>Math.round(d*x));
   if(z.some(t=>t<0)||z.reduce((u,v)=>u+v,0)!==d)continue;
   if(pairs.every(([i,j])=>M*z.reduce((u,t,k)=>u+t*(bit(path[k],i)+bit(path[k],j)),0)>=T*d)){
    largeDenom=Math.max(largeDenom,d);
    return z.flatMap((t,i)=>t?[[i,t]]:[]);
   }
  }
  throw Error('no exact dual');
 }
 function search(path, used){
  nodes++;maxdepth=Math.max(maxdepth,path.length);
  const out=lp([...clamp,obj,...path.map(s=>[...vec[s],1])],[M,-M,M,-M,M,...path.map(()=>T)],obj);
  if(!out||out[0]<1e-7){leaves++;return [null,cert(path)]}
  const x=out[1];let best=-1,y=-1;
  for(const s of cuts)if(!used.has(s)){
   const v=V.reduce((acc,i)=>acc+x[i]*bit(s,i),0), mz=Math.min(v,2*M-v);
   if(mz>y){y=mz;best=s}
  }
  if(y<T-1e-7)throw new LowerWitness('new lower witness '+JSON.stringify({root,x,missing,y,path}));
  if(best<0)throw Error('no cuts');
  used.add(best);
  const branch=[best,search([...path,best],used),search([...path,R^best],used)];
  used.delete(best);
  return branch;
 }
 return [root,search([],new Set())];
});
return {stats:{roots:roots.length,cuts:cuts.length,nodes,leaves,maxdepth,largeDenom},trees};
}



// Independent replay: adjacency by pair scans and explicit cut coverage.
function exactReplay(missing, proof){
 const bad=new Set(missing.map(([i,j])=>i*N0+j));
 const indices=s=>Array.from({length:N0},(_,i)=>i).filter(i=>Math.floor(s/2**i)%2);
 const connects=s=>{
  const all=indices(s), seen=new Set(all.slice(0,1));
  for(const i of seen)for(const j of all)if(i!==j&&!bad.has(N0*Math.min(i,j)+Math.max(i,j)))seen.add(j);
  return seen.size===all.length;
 };
 const valid=s=>connects(s)&&connects(R-s);
 const roots=new Map(proof.trees);
 let leaves=0,tight=0,nodes=0;
 function test(root,tree,path){
  nodes++;
  const [s,a,b]=tree;
  if(s===null){
   if(!Array.isArray(a)||!a.length||tree.length!==2)throw Error('empty certificate');
   const inds=new Set();
   let total=0n;const c=Array(N0).fill(0n);
   for(const [k,w] of a){
    if(!Number.isSafeInteger(k)||k<0||k>=path.length||inds.has(k)||!Number.isSafeInteger(w)||w<=0)throw Error('invalid leaf coefficient');
    inds.add(k);const z=BigInt(w);total+=z;
    for(const i of indices(path[k]))c[i]+=z;
   }
   for(const i of indices(root))for(const j of indices(R-root)){
    if(BigInt(M)*(c[i]+c[j])<BigInt(T)*total)throw Error('false leaf');
   }
   if(indices(root).some(i=>indices(R-root).some(j=>BigInt(M)*(c[i]+c[j])===BigInt(T)*total)))tight++;
   leaves++;return;
  }
  if(!Number.isSafeInteger(s)||s<1||s>=R||!valid(s)||path.includes(s)||path.includes(R-s)||tree.length!==3)throw Error('invalid branching cut');
  test(root,a,[...path,s]);test(root,b,[...path,R-s]);
 }
 let rootsFound=0;
 for(let r=1;r<=R>>1;r++)if(!valid(r)){
  if(!roots.has(orb[r])||valid(orb[r]))throw Error('missing root');
  if(orb[r]!==r)continue;
  test(r,roots.get(r),[]);rootsFound++;
 }
 if(rootsFound!==proof.trees.length)throw Error('extraneous root');
 return {rootsFound,nodes,leaves,tight};
}



function* sizes(n,lower=3){if(n===0){yield [];return;}for(let c=lower;c<=n;c++){if(c===4)continue;for(const tail of sizes(n-c,c))yield [c,...tail];}}

const cases=N0===7?[
 ['C7',[7],[]],['C3+C3+P1',[3,3],[1]],['C6+P1',[6],[1]],['C5+P2',[5],[2]],['C3+P4',[3],[4]],
 ['P7',[],[7]],['P3+P4',[],[3,4]],['C3+P3+P1',[3],[3,1]],['C3+P2+P2',[3],[2,2]]
]:[
 ['C3+C3',[3,3],[]],['P4+P1+P1',[],[4,1,1]],['C6',[6],[]],['C5+P1',[5],[1]],
 ['P6',[],[6]],['P5+P1',[],[5,1]]
];
for(const [name,cy,pa] of cases){
 let missing=[],j=0;
 for(const c of cy){for(let i=0;i<c;i++){const x=j+i,y=j+(i+1)%c;missing.push([Math.min(x,y),Math.max(x,y)]);}j+=c;}
 for(const p of pa){for(let i=1;i<p;i++)missing.push([j+i-1,j+i]);j+=p;}
 orb=Array.from({length:R+1},(_,i)=>i);
 try{
  const proof=gen(missing), details=exactReplay(missing,proof);
  console.log(JSON.stringify({name,cy,pa,missing,M,T,stats:proof.stats,replay:details}));
  if(process.env.FREEZE)require('node:fs').writeFileSync('n'+N0+'-'+name+'-'+M+'-'+T+'.json',JSON.stringify({name,cy,pa,missing,M,T,trees:proof.trees}));
 }catch(e){
  if(!(e instanceof LowerWitness))throw e;
  console.log(name+" "+e.message);
 }
}
