const max=(a,b)=>a>b?a:b;
function dp(n,a,b,c,d,K){
 const m=(k,h)=>a**BigInt(h)*(b-a)**BigInt(k-h)*b**BigInt(n-k);
 const stop=(k,h)=>c*(K*BigInt(n-k)*m(k,h)+(h?(K-1n)*BigInt(h)*m(k-1,h-1):0n));
 const v=Array.from({length:n+1},()=>Array(n+1).fill(0n));
 for(let k=n-1;k>=0;k--)for(let h=0;h<=k;h++)
 v[k][h]=(d*K-c*K+c)*m(k,h)+v[k+1][h]+max(stop(k+1,h+1),v[k+1][h+1]);
 return [v[0][0],BigInt(n)*b**BigInt(n)*d*K];
}
function tree(n,a,b,c,d,K){
 const mass=new Map(), z=[0,c,c+(d-c)*K];
 function permutations(items,p,w){
  if(p.length===n){for(let k=1;k<=n;k++){let h=p.slice(0,k);mass.set(h,(mass.get(h)||0n)+w);}return;}
  items.forEach((x,i)=>permutations(items.filter((_,j)=>i!==j),p+x,w));
 }
 for(let mask=0;mask<1<<(n-1);mask++){
  let rest=[],w=1n;
  for(let i=0;i<n-1;i++){let h=(mask>>i)&1;rest.push(h);w*=h?a:b-a;}
  permutations([1,...rest],"",w*(K-1n));permutations([2,...rest],"",w);
 }
 function v(h){if(!mass.has(h))return 0n;const stop=BigInt(z[Number(h.at(-1))])*mass.get(h);
 return h.length===n?stop:max(stop,v(h+0)+v(h+1)+v(h+2));}
 let fact=1n;for(let i=1;i<=n;i++)fact*=BigInt(i);
 return [v("0")+v("1")+v("2"),fact*b**BigInt(n-1)*K*d];
}
function gcd(a,b){return b?gcd(b,a%b):a;}
let count=0;
for(let n=2;n<=5;n++) for(let [a,b] of [[1n,5n],[1n,3n],[2n,3n]])
for(let [c,d] of [[1n,3n],[1n,2n],[3n,5n]])for(let K of [10n,1000n]){
 let p=[n,a,b,c,d,K], [x,y]=dp(...p), [u,v]=tree(...p);
 if(x*v!==u*y)throw Error("DP/tree mismatch");count++;}
console.log("Separate tree enumerations:",count);
for(let [p,r,s] of [[[3,1n,3n,1n,2n,100n],7n,8n],[[20,3n,40n,6n,13n,1000n],5n,6n]]){
 let [x,y]=dp(...p),g=gcd(x,y);
 if(x*s>=y*r)throw Error("Threshold failed");
 console.log(p[0],String(x/g)+"/"+String(y/g),Number(x)/Number(y));
}
const [x100,y100]=dp(100,1n,67n,9n,20n,1000n);
if(1000n*x100>=827n*y100)throw Error("100-item threshold failed");
console.log(100,"floor(10^9 R)",String(1000000000n*x100/y100));
const params=[3,3n,10n,51n,100n,1000n];
const [px,py]=dp(...params),[tx,ty]=tree(...params);
if(px*10000000n!==8677833n*py||px*ty!==tx*py)
 throw Error("stronger 3-item fixture did not match exact value or independent tree");
console.log("stronger 3-item fixture",String(px)+"/"+String(py),"independent tree",String(tx)+"/"+String(ty));

for(const [args,known] of [[[20,3n,40n,6n,13n,1000n],831460088593n],[[100,1n,67n,9n,20n,1000n],826192983583n]]){
 const [x,y]=dp(...args), floor=1000000000000n*x/y;
 if(floor!==known)throw Error("12-digit floor mismatch");
 console.log(args[0],"floor(10^12 R)",String(floor));
}
