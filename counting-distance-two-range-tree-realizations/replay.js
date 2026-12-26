"use strict";
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const bit=(x,y)=>1<<(2*x+y);
let seed=20261226;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
function solve(G,U,R,W) {
  const n=G.length;
  // Collapse intra-group equality/disequality by explicit BFS on a parity graph.
  const a=Array.from({length:n},()=>[]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(G[i]===G[j]){
    let m=R[i][j];if(m===0)return [0n,0n];if(m!==15){assert(m===9||m===6,"intragroup");let p=m===6?1:0;a[i].push([j,p]);a[j].push([i,p]);}
  }
  let c=Array(n).fill(-1),s=Array(n),groups=[];
  for(let i=0;i<n;i++)if(c[i]<0){let k=groups.length;groups.push(G[i]);c[i]=k;s[i]=0;let q=[i];for(let j of q)for(let [l,p] of a[j]){
    if(c[l]<0){c[l]=k;s[l]=s[j]^p;q.push(l)}else if(s[l]!== (s[j]^p))return [0n,0n];
  }}
  function translate(c,s,m){
    let u=Array(m).fill(3),r=Array.from({length:m},()=>Array(m).fill(15)),w=Array.from({length:m},()=>[1n,1n]);
    for(let i=0;i<n;i++)for(let x=0;x<2;x++){w[c[i]][x]*=W[i][x^s[i]];if(!(U[i]&(1<<(x^s[i]))))u[c[i]]&=~(1<<x)}
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<2;x++)for(let y=0;y<2;y++)if(!(R[i][j]&bit(x^s[i],y^s[j]))){
      let b=c[i],d=c[j];if(b===d){if(x===y)u[b]&=~(1<<x)}else if(b<d)r[b][d]&=~bit(x,y);else r[d][b]&=~bit(y,x);
    }
    return {u,r,w}
  }
  let {u,r}=translate(c,s,groups.length),k=groups.length,m=2*k;
  // Reachability-based SCC for bounded replay; no transitive implications added to final constraints.
  let h=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>i===j));
  for(let i=0;i<k;i++)for(let x=0;x<2;x++)if(!(u[i]&(1<<x)))h[2*i+x][2*i+(x^1)]=true;
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)for(let x=0;x<2;x++)for(let y=0;y<2;y++)if(!(r[i][j]&bit(x,y))){
    h[2*i+x][2*j+(y^1)]=true;h[2*j+y][2*i+(x^1)]=true;
  }
  for(let l=0;l<m;l++)for(let i=0;i<m;i++)if(h[i][l])for(let j=0;j<m;j++)h[i][j] ||= h[l][j];
  for(let i=0;i<k;i++)if(h[2*i][2*i+1]&&h[2*i+1][2*i])return [0n,0n];
  let d=Array(k).fill(-1),e=Array(k),ng=[],members=[];
  for(let i=0;i<k;i++)if(d[i]<0){let z=ng.length;members.push(new Set());for(let j=i;j<k;j++)for(let x=0;x<2;x++)if(h[2*i][2*j+x]&&h[2*j+x][2*i]){assert(d[j]<0,"paired scc");d[j]=z;e[j]=x;members[z].add(groups[j])}
    ng.push(members[z].size===1?[...members[z]][0]:"mixed:"+z)
  }
  for(let i=0;i<n;i++){s[i]^=e[c[i]];c[i]=d[c[i]]}
  k=ng.length;let tr=translate(c,s,k);u=tr.u;r=tr.r;let w=tr.w;
  function rel(i,j,x,y){return i<j?Boolean(r[i][j]&bit(x,y)):Boolean(r[j][i]&bit(y,x))}
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)assert(ng[i]===ng[j]?r[i][j]===15:r[i][j]!==15,"group invariant");
  let cubes=[],seen=new Set();
  for(let i=0;i<k;i++){
    let v=u.slice(),ok=true;
    for(let j=0;j<k;j++)if(ng[i]!==ng[j]){
      let mask=0;for(let y=0;y<2;y++)if(rel(i,j,0,y)&&rel(i,j,1,y))mask|=1<<y;assert(mask!==3,"outside unique");v[j]&=mask;if(!v[j])ok=false;
    }
    if(!ok)continue;
    for(let j=0;j<k;j++)if(ng[j]!==ng[i]){
      let y=v[j]===1?0:1;
      for(let l=0;l<k;l++)if(l!==j)for(let x=0;x<2;x++)if(!rel(l,j,x,y))v[l]&=~(1<<x);
    }
    if(v.some(x=>!x)||v[i]!==3)continue;
    let key=v.join("");if(!seen.has(key)){seen.add(key);cubes.push(v)}
  }
  function weight(x){return x.reduce((p,b,i)=>p*w[i][b],1n)}
  if(!cubes.length){
    // For bounded replay only: obtain witness by enumeration (production use 2SAT).
    let found=[];
    for(let mask=0;mask<(1<<k);mask++){let x=Array.from({length:k},(_,i)=>(mask>>i)&1);if(x.every((v,i)=>u[i]&(1<<v))&&x.every((v,i)=>x.every((z,j)=>j<=i||rel(i,j,v,z))))found.push(x)}
    assert(found.length<=1,"no cubes multiple solutions");return found.length?[1n,weight(found[0])]:[0n,0n];
  }
  let count=0n,ws=0n,pts=new Map();
  for(let v of cubes){let a=1n,b=1n;for(let i=0;i<k;i++){a*=BigInt(v[i]===3?2:1);b*=((v[i]&1)?w[i][0]:0n)+((v[i]&2)?w[i][1]:0n)} count+=a;ws+=b}
  for(let i=0;i<cubes.length;i++)for(let j=i+1;j<cubes.length;j++){
    let a=cubes[i].map((v,k)=>v&cubes[j][k]);if(a.some(x=>!x))continue;assert(!a.includes(3),"intersection not point");let x=a.map(v=>v===1?0:1);pts.set(x.join(""),x)
  }
  for(let x of pts.values()){let a=BigInt(cubes.filter(c=>x.every((v,i)=>c[i]&(1<<v))).length-1);count-=a;ws-=a*weight(x)}
  return [count,ws]
}
function brute(G,U,R,W){let n=G.length,c=0n,w=0n;for(let b=0;b<(1<<n);b++){let x=Array.from({length:n},(_,i)=>(b>>i)&1);if(x.every((v,i)=>U[i]&(1<<v))&&x.every((v,i)=>x.every((z,j)=>j<=i||R[i][j]&bit(v,z)))){c++;w+=x.reduce((p,v,i)=>p*W[i][v],1n)}}return [c,w]}
let random=0,geom=0,pairs=0,extreme=0,colors=0;
for(let trial=0;trial<900;trial++){
  let n=1+rng(8),g=Array.from({length:n},()=>rng(4)),u=Array.from({length:n},()=>rng(5)?3:1+rng(3)),r=Array.from({length:n},()=>Array(n).fill(15)),w=Array.from({length:n},()=>[BigInt(rng(7)-3),BigInt(rng(7)-3)]),x=Array.from({length:n},()=>rng(2));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if(g[i]===g[j])r[i][j]=[15,15,9,6,0][rng(5)];else r[i][j]=rng(15);
    if(trial%3===0){if(g[i]===g[j]&&r[i][j]!==15)r[i][j]=(x[i]===x[j])?9:6;else if(g[i]!==g[j])r[i][j]|=bit(x[i],x[j]);u[i]|=1<<x[i];u[j]|=1<<x[j]}
    if(g[i]!==g[j]&&r[i][j]===15)r[i][j]^=1<<((2*x[i]+x[j]+1)%4);
  }
  let a=solve(g,u,r,w),b=brute(g,u,r,w);assert(a.every((v,i)=>v===b[i]),"random "+trial+" "+a+" vs "+b);random++;
}
function dist(n,edges){let d=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:n+1));for(let [a,b] of edges)d[a][b]=d[b][a]=1;for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)d[i][j]=Math.min(d[i][j],d[i][k]+d[k][j]);return d}
for(let trial=0;trial<300;trial++){
 let b=2+rng(4),E=[];for(let i=1;i<b;i++)E.push([i,rng(i)]);let D=dist(b,E),n=1+rng(7),g=Array.from({length:n},()=>rng(E.length)),u=Array(n).fill(3),r=Array.from({length:n},()=>Array(n).fill(15)),w=Array.from({length:n},()=>[BigInt(rng(4)+1),BigInt(rng(4)+1)]),x=Array.from({length:n},()=>rng(2));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  let L=2+D[E[g[i]][x[i]]][E[g[j]][x[j]]],lo=L-rng(2),hi=lo+1,m=0;
  for(let v=0;v<2;v++)for(let z=0;z<2;z++){let d=2+D[E[g[i]][v]][E[g[j]][z]];if(d>=lo&&d<=hi)m|=bit(v,z)}
  if(g[i]===g[j])assert([0,6,9,15].includes(m),"same-edge relation");else assert(m!==15,"different-edge relation");
  r[i][j]=m;pairs++;
 }
 let a=solve(g,u,r,w),bb=brute(g,u,r,w);assert(a.every((v,i)=>v===bb[i]),"geometry");geom++;
}
function allTrees(n){if(n===1)return [[]];let out=[];for(let q=0;q<n**(n-2);q++){let p=q,S=[];for(let j=0;j<n-2;j++){S.push(p%n);p=Math.floor(p/n)}let deg=Array(n).fill(1);for(let v of S)deg[v]++;let e=[];for(let v of S){let i=deg.indexOf(1);e.push([i,v]);deg[i]--;deg[v]--}e.push(deg.map((x,i)=>x===1?i:-1).filter(x=>x>=0));out.push(e)}return out}
for(let n=2;n<=4;n++){
 let T=allTrees(n),P=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)P.push([i,j]);let DD=T.map(e=>dist(n,e)),patterns=[];for(let i=1;i<n;i++){patterns.push([i,i]);if(i+1<n)patterns.push([i,i+1])}
 let best=0;
 for(let b=0;b<patterns.length**P.length;b++){let q=b,I=[];for(let j of P){I.push(patterns[q%patterns.length]);q=Math.floor(q/patterns.length)}
 let c=DD.filter(D=>P.every(([i,j],k)=>D[i][j]>=I[k][0]&&D[i][j]<=I[k][1])).length;best=Math.max(best,c);extreme++;
 }
 assert(best===(n===2?1:n===3?3:4),"extreme max");
}
for(let n=1;n<=4;n++){
 let E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 for(let graph=0;graph<(1<<E.length);graph++)for(let q=0;q<3**n;q++){
  let p=q,c=[];for(let i=0;i<n;i++){c.push(p%3);p=Math.floor(p/3)}
  let D=dist(n+4,[[0,1],[0,2],[0,3],...c.map((v,i)=>[i+4,v+1])]),ok=true;for(let i=0;i<n;i++){assert(D[0][i+4]===2,"root");for(let a=1;a<=3;a++)assert([1,3].includes(D[i+4][a]),"anchor")}
  for(let [i,j] of E){let k=E.findIndex(([a,b])=>i===a&&j===b),low=(graph>>k)&1?3:2;ok&&=D[i+4][j+4]>=low&&D[i+4][j+4]<=4}
  assert(ok===E.every(([i,j],k)=>!((graph>>k)&1)||c[i]!==c[j]),"color reduction");colors++;
 }
}
console.log("PASS "+JSON.stringify({random,geom,pairs,extreme,colors}));
