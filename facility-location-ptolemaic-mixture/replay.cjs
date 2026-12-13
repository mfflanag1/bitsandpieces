'use strict';
const assert=require('node:assert/strict');
function gcd(a,b){a=a<0n?-a:a;while(b){let r=a%b;a=b;b=r;}return a;}
function Q(a,b=1n){if(b<0n){a=-a;b=-b;}let g=gcd(a,b);return [a/g,b/g];}
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), sub=(x,y)=>Q(x[0]*y[1]-y[0]*x[1],x[1]*y[1]), mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]), le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
const zero=Q(0n),one=Q(1n);
const mn=(a,b)=>a<b?a:b;
function nonnegative(x,y,d){ // x+y*sqrt(d)>=0, via exact squared comparison
 if(x[0]>=0n&&y[0]>=0n)return true;
 if(x[0]<0n&&y[0]<=0n)return false;
 let lx=x[0]*y[1],ly=y[0]*x[1],X=lx*lx,Y=d*ly*ly;
 return x[0]>=0n?X>=Y:Y>=X;
}
function cost(D,M){
 const n=M.length,N=M.reduce((a,b)=>a+b,0n),C=D.map((r,i)=>r.map((d,j)=>M.reduce((s,w,k)=>s+w*mn(D[i][k],D[j][k]),0n)));
 const f=D.map((r,i)=>r.reduce((s,z,j)=>s+M[j]*z,0n)), pnum=D.map((r,i)=>r.reduce((s,d,j)=>s+M[j]*d*C[i][j],0n));
 let OPT=null, optpair=null, ga=0n,gd=0n;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if(OPT===null||C[i][j]<OPT){OPT=C[i][j];optpair=[i,j];}
  const w=M[i]*M[j]*D[i][j];ga+=w*C[i][j];gd+=w;
 }
 let P=f.reduce((s,z,i)=>add(s,Q(M[i]*pnum[i],N*z)),zero);return {P,G:Q(ga,gd),OPT,optpair};
}
function check(D,M){
 const {P,G,OPT,optpair}=cost(D,M),[i,j]=optpair,delta=D[i][j];assert(OPT>0n);
 let spread=M.reduce((s,w,k)=>{const c=mn(D[k][i],D[k][j]);return s+w*c*mn(c,delta);},0n);
 const q=Q(spread,delta);
 assert(nonnegative(sub(add(Q(4n*OPT),mul(Q(9n),q)),P),mul(Q(-4n),q),6n));
 assert(le(G,add(Q(3n*OPT),q)));
 const s=sub(Q(3n*OPT),G);
 assert(nonnegative(add(sub(add(Q(OPT),G),P),mul(Q(-8n),s)),mul(Q(4n),s),6n));
 return {P,G,OPT,optpair};
}
function three(D,M){
 const {P,G,OPT,optpair}=check(D,M);
 let [i,j]=optpair,k=3-i-j;
 if(D[i][k]>D[j][k])[i,j]=[j,i];
 const a=Q(D[i][k],D[i][j]),b=Q(D[j][k],D[i][j]),t=Q(M[i],M[j]),c=Q(M[k],M[j]);
 const p=le(a,one)?a:one,q=le(b,one)?b:one,v=div(mul(b,p),a),u=add(one,mul(c,a)),w=add(one,div(mul(c,b),t));
 assert.deepEqual(G,div(mul(Q(OPT),add(add(one,q),v)),add(add(u,w),Q(-1n))));
 const numer=add(add(div(mul(t,add(one,q)),u),div(add(one,v),w)),div(mul(t,add(q,v)),add(mul(t,a),b)));
 assert.deepEqual(P,div(mul(Q(OPT),numer),add(add(t,one),c)));
 for(const f of [Q(0n),Q(1n,5n),Q(1n,2n),Q(2n,3n),Q(4n,5n),one]){
  let R=div(add(mul(f,P),mul(sub(one,f),G)),Q(OPT));
  assert(le(R,add(Q(3n),f))||nonnegative(sub(add(Q(4n),mul(Q(6n),f)),R),mul(Q(-4n),f),3n));
 }
}
let triples=0;
for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let c=1n;c<=8n;c++)if(a+b>=c&&a+c>=b&&b+c>=a){
 let D=[[0n,a,b],[a,0n,c],[b,c,0n]];
 for(const M of [[1n,1n,1n],[1n,2n,3n],[100n,87n,1n],[50n,1n,1n]]){
  three(D,M);triples++;
 }
}
let s=873649153;
const rand=k=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return (s>>>10)%k;};
let general=0;
for(let n=4;n<=8;n++)for(let a=0;a<100;a++){
 let D=Array.from({length:n},()=>new Array(n).fill(0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=BigInt(a%2&&j>i+1 ? 500: 1+rand(50));
 for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)D[i][j]=mn(D[i][j],D[i][k]+D[k][j]);
 check(D,Array.from({length:n},()=>BigInt(1+rand(50))));
 general++;
}
const C=(a,b,c)=>[[0n,a,b],[a,0n,c],[b,c,0n]];
const n=10000n,n2=n*n;
// 3+lambda branch: heavy 0, light epsilon and 1; integer-scaled.
const nearly=cost(C(1n,n2,n2-1n),[n,1n,1n]);
assert(le(Q(399n,100n),div(nearly.P,Q(nearly.OPT))));
assert(le(Q(299n,100n),div(nearly.G,Q(nearly.OPT))));
// Other branch: masses approximating 1+sqrt(3), light 2.
const spread=cost(C(1n,2n,1n),[27321n,n,1n]);
assert(le(Q(307n,100n),div(spread.P,Q(spread.OPT))));
assert(le(Q(399n,100n),div(spread.G,Q(spread.OPT))));
assert.equal(triples,1376);assert.equal(general,500);
// Scalar discriminant certificates: 399/500 is >4sqrt(6)-9, and t=2 sufficient.
assert.equal(4899n**2n-96n*500n**2n,201n);
assert.equal(399n**2n+78n*399n*500n-63n*500n**2n,-29799n);
console.log({triples,general,nearTightFamilies:2});
