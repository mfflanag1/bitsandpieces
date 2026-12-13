const n=625,a=3n,b=1250n,c=9n,d=20n,K=100000n;
function powers(x){const z=[1n];for(let i=1;i<=n;i++)z.push(z[i-1]*x);return z;}
const pa=powers(a),pz=powers(b-a),pb=powers(b),v=Array(n+1).fill(0n);
const m=(k,h)=>pa[h]*pz[k-h]*pb[n-k];
let states=0;
for(let k=n-1;k>=0;--k)for(let h=0;h<=k;h++){
 const stop=c*(K*BigInt(n-k-1)*m(k+1,h+1)+BigInt(h+1)*(K-1n)*m(k,h));
 v[h]=(d*K-c*K+c)*m(k,h)+v[h]+(stop>v[h+1]?stop:v[h+1]);
 states++;
}
const den=BigInt(n)*pb[n]*d*K,floor=10n**20n*v[0]/den;
if(40n*v[0]>=33n*den || floor!==82499702860436206996n || states!==195625)throw Error('certificate failed');
console.log({states,floorTimes1e20:String(floor),strictUpper:'33/40'});
