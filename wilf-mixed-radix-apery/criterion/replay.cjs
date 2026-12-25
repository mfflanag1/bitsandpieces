"use strict";
const assert=require("node:assert/strict");
const gcd=(a,b)=>b?gcd(b,a%b):a;
function family(t){
 const rho=t*t,m=4*t**6,d=4*t**4,b=m+m/t,c=2*m+m/(t*t),step=m/rho;
 const high=[];for(let r=1;high.length<d-3;r++)if(r%step)high.push(m*m+r);
 const gens=[m,b,c,...high];
 assert.equal(gens.length,d);assert.equal(gens.reduce(gcd),1);
 assert.equal(m/gcd(m,b),t);assert.equal(gcd(m,b)/gcd(gcd(m,b),c),t);
 assert(high.every(x=>x>=m*m+1&&x<m*m+m&&x%step));
 const box=[];for(let i=0;i<t;i++)for(let j=0;j<t;j++)box.push(i*b+j*c);
 assert.equal(new Set(box.map(x=>x%m)).size,rho);
 const phiBound=box.reduce((s,x)=>s+Math.floor(x/m),0), linear2=3*t**3-2*t*t-1;
 assert(2*phiBound<=linear2);
 const y=rho-1+phiBound+rho-1;
 assert(m-d>=y*(y-1)/2+1);
 const oldY=rho-1+Math.ceil(3*rho*(rho-1)/2);
 assert(m-d<oldY*(oldY-1)/2+1);
 return {m,d,gens,phiBound};
}
class Heap{
 constructor(){this.h=[]}
 push(a){let h=this.h,j=h.length;h.push(a);while(j){let i=(j-1)>>1;if(h[i][0]<=a[0])break;h[j]=h[i];j=i;}h[j]=a;}
 pop(){const h=this.h,a=h[0],v=h.pop();if(h.length){let i=0;while(2*i+1<h.length){let j=2*i+1;if(j+1<h.length&&h[j+1][0]<h[j][0])j++;if(h[j][0]>=v[0])break;h[i]=h[j];i=j;}h[i]=v;}return a;}
}
const f=family(4), {m,d,gens,phiBound}=f;
const dist=Array(m).fill(Infinity),heap=new Heap();dist[0]=0;heap.push([0,0]);let relaxations=0;
while(heap.h.length){const [w,u]=heap.pop();if(w!==dist[u])continue;
 for(let i=1;i<gens.length;i++){const z=w+gens[i],v=z%m;relaxations++;if(z<dist[v]){dist[v]=z;heap.push([z,v]);}}
}
assert(dist.every(Number.isFinite));assert.equal(relaxations,m*(d-1));
const sorted=dist.slice().sort((a,b)=>a-b), Phi=sorted.slice(1,16).reduce((a,w)=>a+Math.floor(w/m),0);
assert(Phi<=phiBound);
const conductor=sorted.at(-1)-m+1,genus=dist.reduce((a,w)=>a+Math.floor(w/m),0);
const surplus=BigInt(d)*BigInt(conductor-genus)-BigInt(conductor);
assert(surplus>=0n);
console.log(JSON.stringify({m,d,phiBound,Phi,conductor,genus,WilfSurplus:String(surplus),relaxations}));
