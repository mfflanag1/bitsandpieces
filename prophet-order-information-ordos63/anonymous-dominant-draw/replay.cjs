const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
// Each law is four equally likely atoms; each full sample has weight 1/384.
const sum=a=>a.reduce((x,y)=>x+y,0n);
const gt=(a,b)=>a>b?a:b;
function paths(laws){
 const out=[];
 for(const a of laws[0])for(const b of laws[1])for(const d of laws[2])
 for(const ord of orders){const r=[a,b,d];out.push(ord.map(i=>r[i]));}
 return out;
}
function best(rows, observations,force=false){
 const root={n:0n,money:0n,next:new Map()};
 for(const xs of rows){
  let at=root;
  for(const x of xs){
   const label=observations(x);
   if(!at.next.has(label))at.next.set(label,{n:0n,money:0n,next:new Map()});
   at=at.next.get(label);at.n++;at.money+=BigInt(x);
  }
 }
 const take=new Map();
 function walk(node,h,k){
  const stay=sum([...node.next].map(([j,next])=>walk(next,h+j+',',j)));
  const stop=h!=='' && (k==='H'&&force || k!=='L'&&node.money>stay);
  take.set(h,stop);
  return stop?node.money:stay;
 }
 return [walk(root,'',''),take];
}
function chosen(xs,observe,take){
 let h='';
 for(const x of xs){h+=observe(x)+',';if(observe(x)==='H'||take.get(h))return BigInt(x);}
 return 0n;
}
let strict=0;
function test(laws,s){
 const A=laws[0],B=laws[1],D=laws[2],delta=BigInt(D.filter(x=>x<s).length);
 const C=[A.map(x=>Math.min(s,x)),B.map(x=>Math.min(s,x)),D.map(x=>Math.max(s,x))];
 const cp=paths(C),raw=paths(laws),yes=C[2].filter(x=>x>s),scale=BigInt(yes.length||1),hi=sum(yes.map(BigInt));
 const obs=x=>x>s?'H':x===s?'E':'L';
 const coarse=cp.map(xs=>xs.map(x=>x>s?Number(hi):x===s?s*Number(scale):0));
 const os=Number(scale)*s,oc=x=>x>os?'H':x===os?'E':'L';
 const [value,take]=best(coarse,oc,true);
 const lifted=sum(cp.map(xs=>chosen(xs,obs,take)));
 const real=sum(raw.map(xs=>chosen(xs,obs,take)));
 const m=sum(C[2].map(BigInt)),excess=m-4n*BigInt(s);
 let highBefore=0n; // numerator over 96; sum 6m/(m+1) per pair of decoys.
 for(const x of A)for(const y of B){const c=Number(x>s)+Number(y>s); highBefore+=BigInt(6*c/(c+1));}
 const loss=excess*highBefore+96n*BigInt(s)*delta;
 if(value!==scale*lifted||lifted-real>loss)throw Error('clipping/transport mismatch');
 const optimum=best(raw,x=>String(x))[0],off=sum(raw.map(xs=>BigInt(Math.max(...xs))));
 const tail=sum([...A,...B].map(x=>BigInt(Math.max(0,x-s))));
 if(optimum<real||off>96n*(m+tail))throw Error('benchmark mismatch');
 if(loss>lifted-real)strict++;
}
let seed=0x6a09e667;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>16;}
for(let i=0;i<512;i++){
 const s=i%8;
 const laws=Array.from({length:3},(_,j)=>Array.from({length:4},()=>{
  const x=rand();if(i%2)return x%16;
  return j===2?s+x%13:x%(s+1);
 }));
 test(laws,s);
}
console.log({instances:512,strictLossSlack:strict});
