const max=(a,b)=>a>b?a:b;
function tree(a,b,M,c,D,K=0n) {
 const mass={},high={};
 function add(o,k,x){o[k]=(o[k]??0n)+x;}
 for(let u=0;u<2;u++)for(let v=0;v<2;v++){
  const w=(u?a:M-a)*(v?b:M-b);
  for(let j=0;j<3;j++)for(let rev=0;rev<2;rev++){
   const seq=rev?[v,u]:[u,v];
   add(high,seq.slice(0,j).join(''),w*(K?c+(D-c)*K:D-c));
   if(K)for(let k=1;k<=j;k++)add(mass,seq.slice(0,k).join(''),w);
   seq.splice(j,0,1);
   for(let k=1;k<=3;k++)add(mass,seq.slice(0,k).join(''),w*(K?K-1n:1n));
  }
 }
 function rec(h){
  const stop=h.endsWith('1')?c*(mass[h]??0n):0n;
  return h.length===3?stop:max(stop,cont(h));
 }
 function cont(h){return (high[h]??0n)+rec(h+'0')+rec(h+'1');}
 return [cont(''),6n*M*M*D*(K||1n)];
}
function formula(a,b,M,c,D){
 const U=M*M,A=(a+b)*M/2n,B=a*b;
 const v10=(D-c)*(U-A)+D*(U-2n*A+B)+max(c*(U-B),(D+c)*(A-B));
 const v11=(D-c)*A+(D+c)*(A-B)+max(c*(B+2n*A),(D+2n*c)*B);
 return (D-c)*U+v10+max(c*(U+2n*A),v11);
}
let n=0;
for(let a=0n;a<=24n;a++)for(let b=0n;b<=a;b++)for(let c=0n;c<=24n;c++){
 const p=[a,b,24n,c,24n], f=formula(...p), [u,d]=tree(...p), [v,e]=tree(...p,1000n);
 if(u!==2n*f || v*d<u*e)throw Error([a,b,c,f,u,v,d,e].join(','));
 n++;
}
function gcd(a,b){return b?gcd(b,a%b):a;}
const [u,d]=tree(307n,307n,1000n,519751n,1000000n,1000000n);
if(u*1000000n>=867652n*d)throw Error('finite threshold');
const q=gcd(u,d);
console.log({n,u:String(u/q),d:String(d/q),decimal:Number(u)/Number(d)});
