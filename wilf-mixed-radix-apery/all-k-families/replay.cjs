"use strict";
const assert=require("node:assert/strict");
let checked=0;for(let kk=2n;kk<=12n;kk++){
 const A4=kk*(kk+1n),C=((A4+4n)**2n+15n)/16n;
 let t=4n;while(t**(2n*kk-2n)<4n*C)t++;
 for(const T of [t,t+1n,2n*t]){
  const rho=T**kk,m=C*T**(2n*kk+2n),d=m/rho;
  const B4=rho*((T-1n)*A4+2n); // 4 times Phi upper bound
  const y=rho-1n+(B4+4n*(rho-1n)+3n)/4n;
  assert(m-d>=y*(y-1n)/2n+1n);
  const oldY=rho-1n+(3n*rho*(rho-1n)+1n)/2n;
  assert(m-d<oldY*(oldY-1n)/2n+1n);
  assert(m-rho>=d-kk-1n&&d>=rho&&rho>kk+1n);
  assert(m%rho===0n);
  checked++;
 }
}
console.log(JSON.stringify({symbolicParameterChecks:checked}));
