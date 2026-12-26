"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
let seed=20261226;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let graphCases=0,cuts=0,reachPaths=0,sunflowers=0,joins=0,areaControls=0,treeControls=0;
function forestCertificate(n,E,b){
 let selected=new Set();
 for(let r=0;r<b;r++){
  let p=Array.from({length:n},(_,i)=>i);
  function root(a){while(p[a]!==a){p[a]=p[p[a]];a=p[a]}return a}
  for(let [i,[a,c]] of E.entries())if(!selected.has(i)&&root(a)!==root(c)){
   p[root(a)]=root(c);selected.add(i)
  }
 }
 assert(selected.size<=b*(n-1),"forest size");return selected
}
for(let l=0;l<500;l++){
 let n=1+rng(8),E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=rng(4);k>0;k--)E.push([i,j]);
 let b=1+rng(8),F=forestCertificate(n,E,b),U=new Set();
 for(let s=0;s<1<<n;s++){let d=E.map(([i,j],z)=>(((s>>i)^(s>>j))&1)?z:-1).filter(z=>z>=0);if(d.length<=b){for(let e of d){assert(F.has(e),"cut edge missing");U.add(e)}cuts++}}
 assert(U.size<=b*(n-1),"union size");graphCases++;
}
for(let n=1;n<=5;n++){
 let all=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)all.push([i,j]);
 for(let mask=0;mask<(1<<all.length);mask++)for(let b=1;b<=4;b++){
  let E=all.filter((_,i)=>(mask>>i)&1),F=forestCertificate(n,E,b),U=new Set();
  for(let s=0;s<(1<<n);s++){let d=E.map(([i,j],z)=>(((s>>i)^(s>>j))&1)?z:-1).filter(z=>z>=0);
   if(d.length<=b){for(let e of d){assert(F.has(e),"exhaustive cut edge missing");U.add(e)}cuts++}}
  assert(U.size<=b*(n-1),"exhaustive union");graphCases++;
 }
}
function weakReach(G,x,r,rank){
 let out=new Set([x]),n=G.length;
 for(let z=0;z<n;z++)if(rank[z]<=rank[x]){
  let d=Array(n).fill(-1);d[x]=0;let q=[x];for(let v of q){if(v===z){out.add(z);break}if(d[v]===r)continue;for(let y of G[v])if(rank[y]>=rank[z]&&d[y]<0){d[y]=d[v]+1;q.push(y)}}
 }
 return out
}
for(let z=0;z<100;z++){
 let n=3+rng(5),G=Array.from({length:n},()=>[]),ord=Array.from({length:n},(_,i)=>i),r=1+rng(3);
 for(let i=n-1;i>0;i--){let j=rng(i+1);[ord[i],ord[j]]=[ord[j],ord[i]]}let rank=Array(n);ord.forEach((v,i)=>rank[v]=i);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rng(2)){G[i].push(j);G[j].push(i)}
 let W=ord.map((_,i)=>weakReach(G,i,r,rank));
 function visit(P){let a=P[0],b=P[P.length-1],v=P.reduce((x,y)=>rank[x]<rank[y]?x:y);assert(W[a].has(v)&&W[b].has(v),"min path not weak reachable");reachPaths++;
 if(P.length<=r)for(let y of G[b])if(!P.includes(y))visit([...P,y])}
 for(let a=0;a<n;a++)visit([a])
}
function sunflower(F,t,d){
 if(t===1)return [F[0]];if(!d){assert(F.length>=t,"base threshold");return F.slice(0,t)}
 let used=new Set(),chosen=[],others=[];
 for(let f of F){if([...f.c.keys()].some(v=>used.has(v)))others.push(f);else{chosen.push(f);for(let v of f.c.keys())used.add(v)}}
 if(chosen.length>=t)return chosen.slice(0,t);
 let best=[];for(let v of used)for(let color of [0,1]){let a=others.filter(f=>f.c.get(v)===color);if(a.length>best.length){best=a;best.v=v}}
 let v=best.v,selected=sunflower(best.map(f=>({id:f.id,c:new Map([...f.c].filter(([x])=>x!==v))})),t,d-1);
 return selected.map(f=>F.find(g=>g.id===f.id))
}
for(let d=0;d<=3;d++)for(let t=2;t<=3;t++){
 let H=t;for(let j=1;j<=d;j++)H=(t-1)*(2*j*H+1);
 for(let trial=0;trial<10;trial++){
 let F=Array.from({length:H},(_,id)=>{let c=new Map();for(let j=rng(d+1);j>0;j--)c.set(rng(2*d+3),rng(2));return {c,id}});
 let a=sunflower(F,t,d);assert(a.length===t&&new Set(a.map(x=>x.id)).size===t,"indices");let key=null;
 for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){let p=[...a[i].c].filter(([v])=>a[j].c.has(v)).sort((a,b)=>a[0]-b[0]);assert(p.every(([v,c])=>a[j].c.get(v)===c),"colors");let k=JSON.stringify(p);if(key===null)key=k;assert(k===key,"intersection")}
 sunflowers++;
 }
}
// Exact 3-edge-join checks on K4 and triangular prism.
function color(n,E){
 let used=Array(n).fill(0),col=[];function rec(i){if(i===E.length)return true;let [a,b]=E[i];for(let c=0;c<3;c++)if(!((used[a]|used[b])&(1<<c))){used[a]|=1<<c;used[b]|=1<<c;col[i]=c;if(rec(i+1))return true;used[a]^=1<<c;used[b]^=1<<c}return false}
 assert(rec(0),"3 color");return col
}
function PM(n,E){
 let a=Array.from({length:n},()=>[]);for(let [j,[v,w]] of E.entries()){a[v].push([w,j]);a[w].push([v,j])}let out=[];function rec(mask,S){if(mask===(1<<n)-1){out.push(S);return}let v=0;while(mask&(1<<v))v++;for(let [w,e] of a[v])if(!(mask&(1<<w)))rec(mask|(1<<v)|(1<<w),[...S,e])}rec(0,[]);return out
}
function comp(n,E,M){let p=Array.from({length:n},(_,i)=>i),deg=Array(n).fill(0),S=new Set(M);function root(a){while(p[a]!==a)a=p[a];return a}
 for(let [j,[a,b]] of E.entries())if(!S.has(j)){p[root(a)]=root(b);deg[a]++;deg[b]++}assert(deg.every(v=>v===2),"2 factor");return new Set(p.map((_,i)=>root(i))).size
}
let K4={n:4,E:[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]},pr={n:6,E:[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]]};
for(let G of [K4,pr]){G.C=color(G.n,G.E);G.M=PM(G.n,G.E)}
for(let G of [K4,pr])for(let H of [K4,pr])for(let u=0;u<G.n;u++)for(let v=0;v<H.n;v++)for(let M of G.M)for(let N of H.M){
 let g=M.find(i=>G.E[i].includes(u)),h=N.find(i=>H.E[i].includes(v));if(G.C[g]!==H.C[h])continue;
 let E=[],P=[],Gid=Array.from({length:G.n},(_,i)=>i<u?i:i-1),Hid=Array.from({length:H.n},(_,i)=>G.n-1+(i<v?i:i-1));
 function add(a,b,m){if(m)P.push(E.length);E.push([a,b])}
 for(let [i,[a,b]] of G.E.entries())if(a!==u&&b!==u)add(Gid[a],Gid[b],M.includes(i));
 for(let [i,[a,b]] of H.E.entries())if(a!==v&&b!==v)add(Hid[a],Hid[b],N.includes(i));
 for(let c=0;c<3;c++){let a=G.E[G.E.findIndex((e,i)=>e.includes(u)&&G.C[i]===c)].find(x=>x!==u),b=H.E[H.E.findIndex((e,i)=>e.includes(v)&&H.C[i]===c)].find(x=>x!==v);add(Gid[a],Hid[b],G.C[g]===c)}
 let n=G.n+H.n-2,deg=Array(n).fill(0);for(let e of P)for(let v of E[e])deg[v]++;assert(deg.every(x=>x===1),"joined perfect");assert(comp(n,E,P)-1===comp(G.n,G.E,M)-1+comp(H.n,H.E,N)-1,"join additivity");joins++
}
// Flat-area sanity controls: subdivide the equilateral tetrahedron into q^2 unit triangles per face.
// Four original vertices of degree 3 are marked. Barycentric graph distance <=floor(2q/3), then +1.
// Conservative exact consequence F <= 2*(sum marked degrees)*R^2 uses 2pi/(3sqrt(3))<2.
for(let q=1;q<=100;q++){let F=4*q*q,R=Math.floor(2*q/3)+1,L=12;assert(F<=2*L*R*R,"area count");areaControls++}
// Same-depth abstract interface consistency: entries for three parent colors,
// an marked core chooses its separating matching on its designated input color.
for(let trial=0;trial<100;trial++){
 let n=2+rng(50),par=[-1],lev=[0];for(let i=1;i<n;i++){par[i]=rng(i);lev[i]=lev[par[i]]+1}
 let d=1+rng(Math.max(...lev)),sep=Array.from({length:n},()=>rng(3)),mark=Array.from({length:n},(_,i)=>lev[i]===d&&rng(2)===1),total=0;
 // Before marked depth, color classes carry color unchanged; afterwards arbitrary required port class.
 let sepCount=Array(n).fill(0),out=Array.from({length:3},()=>Array(n));
 for(let c=0;c<3;c++)for(let i=0;i<n;i++){let input=par[i]<0?c:out[c][par[i]].get(i);assert(input>=0&&input<3,"input");let selected=mark[i]&&input===sep[i];if(selected){sepCount[i]++;total++}
 let map=new Map();for(let j=i+1;j<n;j++)if(par[j]===i)map.set(j,selected?rng(3):input);out[c][i]=map;
 }
 assert(total===mark.filter(Boolean).length&&mark.every((x,i)=>sepCount[i]===(x?1:0)),"same depth");treeControls++
}
console.log("PASS "+JSON.stringify({graphCases,cuts,reachPaths,sunflowers,joins,areaControls,treeControls}));
