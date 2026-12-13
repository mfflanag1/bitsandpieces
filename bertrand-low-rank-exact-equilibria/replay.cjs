'use strict';
const assert=require('node:assert/strict');
const g=(a,b)=>b===0n?(a<0n?-a:a):g(b,a%b);
const F=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const d=g(a,b);return[a/d,b/d];};
const add=([a,b],[c,d])=>F(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>F(a*c,b*d);
const inv=([a,b])=>F(b,a);
const less=([a,b],[c,d])=>a*d<c*b;
const eq=(a,b)=>!less(a,b)&&!less(b,a);
const sum=a=>a.reduce(add,F(0));
const z=F(0),one=F(1),clip=x=>less(x,z)?z:less(one,x)?one:x;
function check(alpha,beta,u,breaks,tails,atom){
 const n=alpha.length;
 assert(tails.length===breaks.length);
 for(let j=0;j<n;j++){
  assert(eq(tails[0][j],atom[j]));
  assert(eq(tails[tails.length-1][j],one));
  for(let i=0;i<n;i++)if(beta[j][i]&&less(z,atom[j]))assert(eq(atom[i],z));
  const pay1=add(F(alpha[j]),sum(beta[j].map((b,i)=>mul(F(b,2),atom[i]))));
  assert(!less(u[j],pay1));
  if(less(z,atom[j]))assert(eq(u[j],pay1));
  const V=tails.map((s,k)=>add(F(alpha[j]),sum(beta[j].map((b,i)=>mul(F(b),s[i])))));
  for(let k=0;k<breaks.length;k++){
   const upper=mul(u[j],breaks[k]);
   assert(!less(upper,V[k]));
   if(k&&less(tails[k-1][j],tails[k][j]))assert(eq(upper,V[k])&&eq(mul(u[j],breaks[k-1]),V[k-1]));
   if(k)assert(!less(tails[k][j],tails[k-1][j]));
  }
 }
 // On each segment the inequalities after multiplying by reciprocal
 // price are affine; endpoints suffice. Below the last price all
 // tails are 1, and the revenue affine bound only gets larger.
 return n*breaks.length;
}
const X=[F(1),F(2),F(8,3)];
const T=X.map(x=>{const hi=clip(add(x,F(-1))), lo=clip(add(mul(F(3,2),x),F(-3)));return [hi,lo,hi,lo];});
const checks=check([4,1,4,1],[[0,0,4,2],[0,0,2,1],[4,2,0,0],[2,1,0,0]],[F(4),F(3,2),F(4),F(3,2)],X,T,[z,z,z,z]);
const S=[F(1),F(2)];
const checks2=check([2,0,0],[[0,1,1],[1,0,0],[1,0,0]],[F(2),F(1,2),F(1,2)],S,[[F(1,2),z,z],[one,one,one]],[F(1,2),z,z]);
assert(eq(mul(F(2),mul(F(3,4),F(2,3))),one));
assert(eq(mul(F(2),sum([mul(F(3,4),F(1,3)),F(1,4)])),one));
console.log(JSON.stringify({checks,checks2,alternatingDyadicMassIdentity:true}));
