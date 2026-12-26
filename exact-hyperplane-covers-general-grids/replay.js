"use strict";
const assert=(v,m)=>{if(!v)throw Error(m)};
function abs(x){return x<0n?-x:x}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
class Q{
 constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}
 add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
 sub(x){return new Q(this.a*x.b-x.a*this.b,this.b*x.b)}
 mul(x){return new Q(this.a*x.a,this.b*x.b)}
 div(x){return new Q(this.a*x.b,this.b*x.a)}
 cmp(x){let v=this.a*x.b-x.a*this.b;return v<0n?-1:v>0n?1:0}
 pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))}
 abs(){return new Q(abs(this.a),this.b)}
 neg(){return new Q(-this.a,this.b)}
}
const q=(a,b=1)=>new Q(a,b),one=q(1),zero=q(0);
function logBounds(x){
 let u=x.sub(one).div(x.add(one)),u2=u.mul(u),S=zero,p=u;
 for(let h=0;h<100;h++){S=S.add(p.div(q(2*h+1)));p=p.mul(u2)}
 S=S.mul(q(2));
 let E=p.abs().mul(q(2)).div(q(201).mul(one.sub(u2)));
 return [S.sub(E),S.add(E)]
}
let ln2=logBounds(q(2));assert(ln2[0].cmp(zero)>0,"log2>0");
function Hupper(x){let a=logBounds(x),b=logBounds(one.sub(x));return x.mul(a[0]).add(one.sub(x).mul(b[0])).neg().div(ln2[0])}
let rows=[
 [1,8,334,265,310,895],
 [1,4,309,235,290,870],
 [1,2,281,205,270,843],
 [3,4,267,185,260,828],
 [1,1,256,170,255,821],
 [3,2,239,155,240,797],
 [2,1,230,140,235,788],
 [3,1,210,125,225,771],
 [4,1,193,115,220,762],
 [6,1,178,100,210,743],
 [8,1,166,90,205,733]
];
const B=100000000n;
function pow2neg(p,r){p=BigInt(p);r=BigInt(r);let a=0n,b=B+1n,K=B**r,scale=2n**p;
 while(b-a>1n){let c=(a+b)/2n;if(c**r*scale<=K)a=c;else b=c}
 if(a**r*scale===K)return [q(a,B),q(a,B)];return [q(a,B),q(b,B)]
}
let sum=zero,prev=one,prevC=zero,entropyChecks=0;
for(let [p,r,aa,xx,yy,bb] of rows){
 let alpha=q(aa,1000),x=q(xx,1000),y=q(yy,1000),beta=q(bb,1000),L=q(p,r);
 assert(Hupper(y).cmp(beta)<0,"right entropy row "+p+"/"+r);entropyChecks++;
 assert(Hupper(x).add(L.mul(alpha).mul(x).div(one.sub(beta).mul(one.sub(alpha)))).cmp(one)<0,"left entropy row "+p+"/"+r);entropyChecks++;
 let C=one.div(alpha.mul(one.sub(alpha)).mul(x).mul(y)),v=pow2neg(p,r);
 assert(C.cmp(prevC)>=0,"monotonic coefficients");prevC=C;
 sum=sum.add(C.mul(prev.sub(v[0])));prev=v[1]
}
assert(Hupper(q(1,6)).cmp(q(2,3))<0,"tail left");assert(Hupper(q(1,4)).cmp(q(5,6))<0,"tail right");entropyChecks+=2;
assert(q(1024).cmp(prevC)>0,"tail monotonic");sum=sum.add(q(1,2).mul(q(8).add(one.div(ln2[0]))));
assert(sum.cmp(q(152))<0,"constant <152");
// Exact rational ceiling to three decimal places, not a floating estimate.
let ceil=(sum.a*1000n+sum.b-1n)/sum.b;
let KM=0,canopyCases=0,productCases=0;
function product(A){let out=[[]];for(let a of A)out=out.flatMap(x=>a.map(y=>[...x,y]));return out}
for(let sizes of [[2,3,2],[3,3],[2,2,2],[2,4]]){
 let n=sizes.length,A=sizes.map(k=>Array.from({length:k},(_,i)=>i)),G=product(A);
 for(let mask=0;mask<1<<G.length;mask++){
  let U=G.filter((_,i)=>(mask>>i)&1),d=-1;
  for(let J=0;J<1<<n;J++){let idx=Array.from({length:n},(_,i)=>i).filter(i=>(J>>i)&1),keys=new Set(U.map(x=>idx.map(i=>x[i]).join(","))),max=idx.reduce((v,i)=>v*sizes[i],1);if(keys.size===max)d=Math.max(d,idx.length)}
  let bound=0;
  for(let J=0;J<1<<n;J++){let v=1,k=0;for(let i=0;i<n;i++)if((J>>i)&1)k++;else v*=sizes[i]-1;if(k<=d)bound+=v}
  assert(U.length<=bound,"multivalued Sauer");KM++;
 }
}
let seed=20261226;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function canopy(){
 let n=1+rng(4),A=Array.from({length:n},()=>{let k=2+rng(3),a=[0,1];for(let i=2;i<k;i++)a.push(a[i-1]+1+rng(5));return a});
 let ids=Array.from({length:n},(_,i)=>i);for(let j=n-1;j>0;j--){let i=rng(j+1);[ids[i],ids[j]]=[ids[j],ids[i]]}
 let J=ids.slice(0,1+rng(n)),other=ids.filter(i=>!J.includes(i)),P=J.map((_,r)=>A.map((a,i)=>J.includes(i)?(J[r]===i?1:0):a[rng(a.length)])),G=product(A);
 function values(x){return [J.reduce((v,i)=>v+x[i],0)-1,...other.map(i=>x[i]-J.reduce((s,j,r)=>s+x[j]*P[r][i],0))]}
 let B=BigInt(Math.max(1,...G.flatMap(x=>values(x).map(Math.abs)))),K=2n*B+2n;
 function f(x){return values(x).reduce((s,v,i)=>s+BigInt(v)*K**BigInt(i),0n)}
 let set=new Set(P.map(x=>x.join(",")));for(let x of G)assert((f(x)===0n)===set.has(x.join(",")),"canopy hyperplane");
 canopyCases++;return {G,P,f,set}
}
for(let i=0;i<100;i++){let a=canopy(),b=canopy(),B=a.G.reduce((m,x)=>{let v=abs(a.f(x));return v>m?v:m},0n),K=B+1n;
 for(let x of a.G)for(let y of b.G)assert((a.f(x)+K*b.f(y)===0n)===(a.set.has(x.join(","))&&b.set.has(y.join(","))),"product hyperplane");productCases++;
}
const cubeTable=[
 [1250,1325,270],[1325,1400,260],[1400,1500,250],[1500,1600,245],
 [1600,1800,230],[1800,2000,210],[2000,2200,195],[2200,2400,180],[2400,2500,170]
];
let bestProduct=one,cubeEntropyChecks=0,shiftChecks=0,spanChecks=0;
for(let [a,b,c] of cubeTable){
 let lo=q(a,10000),hi=q(b,10000),x=q(c,1000);
 assert(Hupper(x).cmp(one.sub(hi.div(one.sub(hi))))<0,"xor entropy");
 let v=lo.mul(one.sub(lo)).mul(x);if(v.cmp(bestProduct)<0)bestProduct=v;
 assert(v.cmp(q(189,6400))>=0,"xor coeff");cubeEntropyChecks++;
}
assert(bestProduct.cmp(q(189,6400))===0,"exact min");
assert(ln2[0].mul(q(49*189)).cmp(q(6400))>0,"constant <49");
// Exact shift-averaging controls on all subsets of dimensions <=3, all nonempty coordinate blocks.
for(let n=1;n<=3;n++){let N=1<<n;for(let T=0;T<(1<<N);T++){
 let size=0;for(let x=0;x<N;x++)size+=(T>>x)&1;
 for(let mask=1;mask<N;mask++){let v=[];for(let s=mask;s;s=(s-1)&mask)v.push(s);
  let best=0;for(let s of v){let a=0;for(let x=0;x<N;x++)if(((T>>x)&1)&&((T>>(x^s))&1))a++;best=Math.max(best,a)}
  let Q=v.length+1;assert((Q-1)*N*best>=Q*size*size-N*size,"shift mean");
  if(Q*size>=n*N)assert(n*N*best>=(n-1)*size*size,"shift density factor");
  shiftChecks++;
 }
}}
for(let i=0;i<100;i++){
 let n=2+rng(6),G=Array.from({length:1<<n},(_,x)=>x),k=1+rng(n-1),v=Array.from({length:k},(_,i)=>1<<i),masks=G[0];
 let used=k+rng(n-k+1);if(used===n)used=n-1;for(let j=k;j<used;j++)v[rng(k)]|=1<<j;
 let x0=rng(1<<used),orb=new Set([x0]);for(let s of v){for(let x of [...orb])orb.add(x^s)}
 // Following source construction, at least one bit remains; take unit-vector canopy on all remaining bits.
 let m=n-used,P=new Set();for(let x of orb)for(let j=used;j<n;j++)P.add(x|(1<<j));
 function coord(x,j){return (x>>j)&1}
 function F(x){
  let values=[];for(let s of v){let js=Array.from({length:used},(_,i)=>i).filter(j=>(s>>j)&1),r=js[0],t=(coord(x,r)-coord(x0,r))*(1-2*coord(x0,r));
   for(let j of js.slice(1))values.push(coord(x,j)-coord(x0,j)-(1-2*coord(x0,j))*t)}
  let rest=0;for(let j=used;j<n;j++)rest+=coord(x,j);values.push(rest-1);return values
 }
 let B=BigInt(Math.max(1,...G.flatMap(x=>F(x).map(Math.abs)))),K=2n*B+2n;
 for(let x of G){let z=F(x).reduce((s,v,i)=>s+BigInt(v)*K**BigInt(i),0n);assert((z===0n)===P.has(x),"xor product span hyperplane")}spanChecks++
}
console.log("PASS "+JSON.stringify({entropyChecks,cubeEntropyChecks,constantUpperThousandths:Number(ceil),improvedConstantLessThan:49,KM,canopyCases,productCases,shiftChecks,spanChecks}));
