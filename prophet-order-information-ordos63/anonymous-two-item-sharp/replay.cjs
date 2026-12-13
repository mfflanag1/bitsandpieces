'use strict';
const assert=require('node:assert/strict');
const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
function run(xs,P,Q,D,p,d,brute=false){
 let A=0n,B=0n;
 for(let i=0;i<xs.length;i++){A+=xs[i]*P[i];B+=xs[i]*Q[i]}
 if(A>B)[A,B,P,Q,p]=[B,A,Q,P,d-p];
 let U=0n,V=0n,R=0n,loss=0n;
 for(let i=0;i<xs.length;i++){
   const z=xs[i]*D;
   U+=P[i]*max(z,B);
   V+=Q[i]*max(z,A);
   R+=max((p*P[i]+(d-p)*Q[i])*z,p*P[i]*B+(d-p)*Q[i]*A);
   if(A<z&&z<B)loss+=min(p*P[i]*(B-z),(d-p)*Q[i]*(z-A));
 }
 const L=p*U+(d-p)*V,W=min(U,V),M=L-R,K=p*(d-p),J=D*B*K-M*d;
 assert.equal(M,loss);
 assert(J>=0n&&4n*M*M*K<=J*J);
 if(B>0n)assert(J>0n&&4n*M*M*K<J*J);
 if(brute){
   let fixedX=0n,fixedY=0n,anon=0n;
   for(let mask=0;mask<1<<xs.length;mask++){
     let u=0n,v=0n;
     for(let i=0;i<xs.length;i++)for(let j=0;j<xs.length;j++){
       const val=(mask>>i)&1?xs[i]:xs[j];
       u+=P[i]*Q[j]*val;
       v+=Q[i]*P[j]*val;
     }
     fixedX=max(fixedX,u);fixedY=max(fixedY,v);anon=max(anon,p*u+(d-p)*v);
   }
   assert.equal(U,fixedX);assert.equal(V,fixedY);assert.equal(R,anon);
 }
 return [R,W];
}
function* comp(n,k){if(k===1){yield [n];return;}for(let i=0n;i<=n;i++)for(const t of comp(n-i,k-1))yield [i,...t];}
const biases=[[1n,11n],[1n,4n],[1n,2n],[3n,4n],[10n,11n]];
const xs=[0n,1n,3n,5n];
let grid=0,ruleEnumeration=0,sharp=0;
for(const P of comp(5n,4))for(const Q of comp(5n,4))for(const [p,d] of biases){run(xs,P,Q,5n,p,d);grid++;}
for(const P of comp(3n,4))for(const Q of comp(3n,4))for(const [p,d] of biases){run(xs,P,Q,3n,p,d,true);ruleEnumeration++;}
for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(const k of [2n,7n,1000n]){
   const w=a+b,D=w*k,d=a*a+b*b;
   const [R,W]=run([0n,a,a+b*k],[a*k,b*k,0n],[0n,w*(k-1n),w],D,a*a,d,true);
   assert.equal(W,w*D*D);
   assert.equal((d*W-R)*k*w*w,(k-1n)*a*a*b*b*W);
   sharp++;
}
assert.deepEqual([grid,ruleEnumeration,sharp],[15680,2000,192]);
console.log({grid,ruleEnumeration,sharp});
