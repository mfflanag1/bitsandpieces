"use strict";
const assert=require("node:assert/strict");
const prime=n=>n>1&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d!==0);
function exponent(n,p){let k=0;while(n%p===0){n/=p;++k;}return k;}
const examples=[
 [],[[2,1]],[[2,1],[3,1]],[[2,2],[3,1]],[[2,3],[3,1],[7,1]],[[2,4],[3,1],[5,1]],
 [[2,5],[3,1],[5,1],[31,1]],[[2,8],[3,1],[5,1],[17,1]],
 [[2,11],[3,1],[5,1],[11,2],[23,1],[89,1]],
 [[2,16],[3,1],[5,1],[17,1],[257,1]],[[2,17],[3,1],[5,1],[17,1],[257,1],[131071,1]],
 [[2,32],[3,1],[5,1],[17,1],[257,1],[65537,1]]
];
for(let j=0;j<examples.length;++j){
 const fac=examples[j]; let N=1n,T=1n;
 for(const [p,e] of fac){assert.ok(prime(p));const pe=BigInt(p)**BigInt(e);N*=pe;T*=pe-1n;}
 assert.equal(N,(j===0?1n:j===2?3n:2n)*T);
 for(const [q,e] of fac)assert.ok(e>=fac.filter(([p])=>p%q===1).length);
 if(fac.length){
  const prod=fac.reduce((r,[p])=>r*BigInt(p-1),1n);
  assert.equal(T%prod,0n);
 }
}
for(const X of [50,100,200,1000]){
 const P=Array.from({length:X-1},(_,i)=>i+2).filter(prime);
 for(const mode of [0,1]){
  const S=P.filter((p,i)=>mode===0?i%3!==1:p%5!==1||p===X);
  const O=P.filter(p=>!S.includes(p));const B=P.filter(q=>q<=19&&q%3!==1);
  const prod=(A,f)=>A.reduce((r,p)=>r*BigInt(f(p)),1n);
  const F=(q,L)=>L.filter(p=>p%q===1).length;
  const rad=n=>P.filter(q=>n%q===0).reduce((r,q)=>r*q,1);
  const inc=prod(P,q=>BigInt(q)**BigInt(F(q,S)));
  const omit=prod(P,q=>BigInt(q)**BigInt(F(q,P)-F(q,S)));
  assert.equal(inc,prod(S,p=>rad(p-1)));
  assert.equal(omit,prod(O,p=>rad(p-1)));
  assert.ok(omit<=BigInt(X)**BigInt(O.length));
  const extra=prod(S,p=>(p-1)/rad(p-1));
  const fromPowers=prod(P,q=>{
    let tot=0;for(let z=q*q;z<X;z*=q)tot+=F(z,S);
    return BigInt(q)**BigInt(tot);
  });
  assert.equal(extra,fromPowers);
  assert.equal(prod(S,p=>p-1),inc*extra);
  const z=p=>B.filter(q=>p%q===1).length;
  assert.equal(P.reduce((s,p)=>s+z(p),0),B.reduce((s,q)=>s+F(q,P),0));
  assert.equal(P.reduce((s,p)=>s+z(p)*z(p),0),
    B.reduce((s,q)=>s+F(q,P),0)+B.reduce((s,q)=>s+B.reduce((t,r)=>t+(r===q?0:F(q*r,P)),0),0));
  assert.equal(P.reduce((s,p)=>s+z(p),0),S.reduce((s,p)=>s+z(p),0)+O.reduce((s,p)=>s+z(p),0));
  console.log(JSON.stringify({X,mode,primes:P.length,selected:S.length,momentRows:B.length}));
 }
}
console.log("Yamada calibration: all 12 values and exact prime-power factorizations pass");
