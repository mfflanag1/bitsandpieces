"use strict";
const assert=require("node:assert/strict");
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a*b/gcd(a,b);
let RNG=273,tests=0,coreRows=0,integerRows=0,completeFibres=0;
function r(n){RNG=(Math.imul(1664525,RNG)+1013904223)>>>0;return (RNG>>>8)%n;}
const core=[2,4,6,12],Q=[5,7];
const allowed=[...core.map(m=>[m,1,1]),...Q.flatMap(q=>[q,q*q].flatMap(qe=>core.map(m=>[m,q,qe])))];
for(let t=0;t<128;t++){
 const classes=[];
 if(t===0){let i=0;for(const m of [2,4,6,8,12]){let a=0;while(a%5!==i)a+=m;classes.push({m,q:5,qe:5,a});i++;}}
 else
 for(const [m,q,qe] of allowed)if(r(3)!==0)classes.push({m,q,qe,a:r(m*qe)});
 const C=classes.reduce((a,row)=>lcm(a,row.m),1);
 const ord=Object.fromEntries(Q.map(q=>[q,classes.filter(row=>row.q===q).reduce((a,row)=>lcm(a,row.qe),1)]));
 const P=C*Object.values(ord).reduce((a,b)=>a*b,1);
 const actual=new Array(C).fill(0);
 for(let n=0;n<P;n++){
  if(!classes.some(row=>n%(row.m*row.qe)===row.a))actual[n%C]++;
  integerRows++;
 }
 const totals=Object.fromEntries(Q.map(q=>[q,0]));
 for(let x=0;x<C;x++){
  const smooth=classes.some(row=>row.q===1&&x%row.m===row.a%row.m);
  let predicted=smooth?0:1;
  for(const q of Q){
   const applicable=classes.filter(row=>row.q===q&&x%row.m===row.a%row.m);
   let hits=0;
   for(let j=0;j<ord[q];j++)if(applicable.some(row=>j%row.qe===row.a%row.qe))hits++;
   const small=applicable.filter(row=>row.m===2||row.m===6).reduce((a,row)=>a+ord[q]/row.qe,0);
   const large=applicable.filter(row=>row.m!==2&&row.m!==6).reduce((a,row)=>a+ord[q]/row.qe,0);
   assert((q-1)*small<=2*ord[q]);
   if(hits===ord[q]){totals[q]++;completeFibres++;assert((q-1)*large>=(q-3)*ord[q]);}
   predicted*=ord[q]-hits;
  }
  assert.equal(actual[x],predicted);coreRows++;
 }
 for(const q of Q)assert(12*(q-3)*totals[q]<=11*C);
 tests++;
}
assert(completeFibres>0);
const repeated=Array.from({length:5},(_,i)=>2*i);
assert(repeated.every(a=>a%2===0));
assert.equal(new Set(repeated.map(a=>a%5)).size,5);
assert(repeated.length/5>1/(5-1));
console.log(JSON.stringify({tests,coreRows,integerRows,completeFibres,negativeControl:"repeated modulus breaks small-box budget"}));
