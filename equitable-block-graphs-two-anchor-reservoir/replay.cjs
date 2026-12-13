"use strict";
const assert=require("node:assert/strict");
const each=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const sum=a=>a.reduce((r,x)=>r+x,0);
const floor=(n,d)=>Math.floor(n/d), ceil=(n,d)=>Math.floor((n+d-1)/d);
function graph(k,l,r){
 const groups=[each(l,()=>[]),each(l,()=>[])],central=each(k,i=>i);
 let nx=k;for(const side of groups)for(const block of side)for(let i=0;i<k-1;++i)block.push(nx++);
 const leaves=each(r,()=>nx++),cliques=[central,...groups.flatMap((g,a)=>g.map(block=>[a,...block])),...leaves.map(x=>[2,x])];
 return {n:nx,k,l,r,groups,central,leaves,cliques};
}
function fill(rows,counts,color){
 let i=0;
 for(let j=0;j<counts.length;++j){
   assert.ok(counts[j]>=0 && counts[j]<=rows.length);
   for(let b=0;b<counts[j];++b){const row=rows[i%rows.length];const col=i/rows.length|0;assert.ok(col<row.length);color[row[col]]=j;++i;}
 }
 assert.equal(i,sum(rows.map(r=>r.length)));
}
function proveColor(G,q,target,leafCounts,X,Y){
 const color=Array(G.n).fill(-1);
 G.central.forEach((z,j)=>{color[z]=j});
 let row=0;leafCounts.forEach((x,j)=>{for(let i=0;i<x;++i)color[G.leaves[row++]]=j});
 assert.equal(row,G.r);
 fill(G.groups[0],X,color);fill(G.groups[1],Y,color);
 assert.ok(color.every(x=>0<=x&&x<q));
 assert.deepEqual(each(q,j=>color.filter(x=>x===j).length),target);
 for(const cl of G.cliques)assert.equal(new Set(cl.map(v=>color[v])).size,cl.length);
 assert.ok(Math.max(...target)-Math.min(...target)<=1);
}
for(const m of [1,2,3,10]){
 const G=graph(7,60*m,50*m-1), n=G.n,l=G.l,r=G.r;
 assert.equal(n,770*m+6);
 assert.equal(Math.max(7,ceil(n+1,Math.min(l+r+1,2*l+1)+1)),7);
 assert.ok(floor(n,9)>l+1+floor(r,2));
 const R=[77,77,77,77,77,77,77,77,77,77].map((x,j)=>x*m+(j>=2&&j<=7?1:0));
 const X=[0,52*m-1,...each(4,()=>38*m),39*m,39*m+1,39*m,39*m];
 const Y=[52*m,0,...each(4,()=>39*m),...each(4,()=>38*m)];
 proveColor(G,10,R,[25*m-1,25*m],X,Y);
}
function asym(k,l){
 const G=graph(k,l,l),n=G.n,D=l+1+floor(l,2),q=ceil(n,D);
 assert.ok(k>=6&&l>=4&&q>=k);
 const f=floor(n,q), a=n-q*f, R=each(q,i=>f+(i<a?1:0));
 assert.ok(f>=l&&Math.max(...R)<=D);
 const leaf=[Math.max(0,R[0]-1-l),Math.max(0,R[1]-1-l)];
 let free=l-sum(leaf);
 for(let e=0;e<2;++e){const j=Math.min(free,R[e]-1-leaf[e]);leaf[e]+=j;free-=j;}
 assert.equal(free,0);
 const r1=R[0]-1-leaf[0],r2=R[1]-1-leaf[1];
 const X=[0,r2],Y=[r1,0],U=R.slice(2).map((x,i)=>x-(i+2<k?1:0));
 const low=U.map(d=>Math.max(0,d-l)),high=U.map(d=>Math.min(l,d));
 let remain=l*(k-1)-r2-sum(low);
 assert.ok(remain>=0&&sum(high)-sum(low)>=remain);
 for(let i=0;i<U.length;++i){const use=Math.min(remain,high[i]-low[i]);remain-=use;const x=low[i]+use;X.push(x);Y.push(U[i]-x);}
 assert.equal(remain,0);
 proveColor(G,q,R,leaf,X,Y);
 assert.ok(floor(n,D+1)+1<=q);
}
let ac=0;
for(const k of [6,7,10,30,120])for(const l of [4,5,11,20,39]){asym(k,l);++ac;}
{
 const E=[[0,2],[1,2],[0,3],[0,4],[1,5],[1,6]],sets=[];
 for(let s=0;s<128;++s)if(E.every(([a,b])=>!(s&(1<<a))||!(s&(1<<b))))sets.push(s);
 const cap=each(7,j=>Math.max(...sets.filter(s=>s&(1<<j)).map(s=>each(7,k=>Number(!!(s&(1<<k)))).reduce((a,b)=>a+b,0))));
 assert.equal(Math.min(...cap),3);assert.equal(ceil(8,4),2);
 assert.ok(sets.every(s=>!sets.includes(127^s)||!([3,4].includes(each(7,k=>Number(!!(s&(1<<k)))).reduce((a,b)=>a+b,0)))));
 const color=[0,1,2,2,1,0,2];
 assert.ok(E.every(([a,b])=>color[a]!==color[b]));
 assert.deepEqual(each(3,j=>color.filter(x=>x===j).length),[2,2,3]);
}
console.log(JSON.stringify({exact10over7:4,asymptoticColors:ac,forestBaseline:1}));
