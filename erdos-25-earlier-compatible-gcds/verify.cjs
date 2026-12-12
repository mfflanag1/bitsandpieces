const gcd=(x,y)=>y?gcd(y,x%y):x, lcm=(x,y)=>x/gcd(x,y)*y;
const compat=(x,y)=>((x[1]-y[1])%gcd(x[0],y[0]))===0;
const list=(A,i)=>new Set(A.flatMap((d,j)=>{const g=gcd(d[0],A[i][0]);return j<i&&g>1&&compat(d,A[i])?[g]:[];}));
const hits=(n,[q,a])=>n%q===a;
let families=0,footprint=0,validFirstHits=0,contractions=0,count=0,seed=25;
function check(A){
 const L=A.reduce((p,[q])=>lcm(p,q),1);const al=A.map((_,i)=>list(A,i));const K=Math.max(0,...al.map(s=>s.size));
 const U=Array.from({length:L},(_,i)=>i).filter(n=>A.some(q=>hits(n,q))).length;
 families++;
 if(U<L)footprint++;
 for(const X of [1,4,9,17,39,82]){
  const m=A.map(()=>0);
  for(let n=1;n<=X;n++){const k=A.findIndex(q=>n>=q[0]&&hits(n,q));if(k>=0)m[k]++;}
  const S=m.reduce((x,y)=>x+y,0), z=A.map(([q],i)=>q*m[i]);
  if(m.some((x,i)=>x*A[i][0]>X))throw Error("single bound");
  let ss=0n;
  for(let n=0;n<L;n++){
   const h=BigInt(A.reduce((sum,d,i)=>sum+(hits(n,d)?z[i]:0),0));
   ss+=h*h;
  }
  let crt=0n;
  for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(compat(A[i],A[j]))crt+=BigInt(m[i]*m[j]*gcd(A[i][0],A[j][0]));
  if(ss!==BigInt(L)*crt)throw Error("second moment");
  if(ss>BigInt(L)*(BigInt(S)**2n+BigInt((2*K+1)*S*X)))throw Error("diversity bound");
  if(BigInt(S*L)**2n>BigInt(U)*ss)throw Error("Cauchy");
  if(S*(L-U)>(2*K+1)*U*X)throw Error("footprint");
  if(S*L>(2*K+2)*U*X)throw Error("linear footprint");
  if(S)validFirstHits++;
  count++;
 }
 for(let anchor=0;anchor<A.length;anchor++)for(const d of new Set(A.flatMap((x,i)=>i>anchor&&compat(x,A[anchor])&&gcd(x[0],A[anchor][0])>1?[gcd(x[0],A[anchor][0])]:[]))){
  const b=A[anchor][1]%d;
  let J=A.flatMap((x,i)=>i>anchor&&compat(x,A[anchor])&&gcd(x[0],A[anchor][0])===d?[i]:[]);
  const B=J.map(i=>[A[i][0]/d,(A[i][1]-b)/d]);
  for(let ii=0;ii<J.length;ii++){
   const i=J[ii];if(list(B,ii).size>=al[i].size)throw Error("pivot");
   for(let jj=0;jj<ii;jj++){
    const j=J[jj];if(compat(B[ii],B[jj])!==compat(A[i],A[j]))throw Error("compatibility under pinning");
   }
   contractions++;
  }
 }
}
for(let q=2;q<=7;q++)for(let r=q+1;r<=8;r++)for(let s=r+1;s<=9;s++)
 for(let a=0;a<q;a++)for(let b=0;b<r;b++)for(let c=0;c<s;c++)check([[q,a],[r,b],[s,c]]);
const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>16)%n;
for(let k=0;k<1000;k++){
 let A=[];for(let j=0;j<1+rnd(9);j++){const q=2+rnd(9),a=rnd(q);if(!A.some(x=>x[0]===q&&x[1]===a))A.push([q,a]);}
 check(A);
}
console.log({families,footprint,count,validFirstHits,contractions});
