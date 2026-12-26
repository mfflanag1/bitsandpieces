"use strict";
const abs=x=>x<0n?-x:x;function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c;}return a;}
class F {constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n,d);this.n=n/g;this.d=d/g;}add(b){b=f(b);return new F(this.n*b.d+b.n*this.d,this.d*b.d);}sub(b){b=f(b);return new F(this.n*b.d-b.n*this.d,this.d*b.d);}mul(b){b=f(b);return new F(this.n*b.n,this.d*b.d);}div(b){b=f(b);return new F(this.n*b.d,this.d*b.n);}cmp(b){b=f(b);let c=this.n*b.d-b.n*this.d;return c<0n?-1:c>0n?1:0;}eq(b){return this.cmp(b)===0;}str(){return String(this.n)+(this.d===1n?"":"/"+this.d);}}
function f(x){return x instanceof F?x:new F(x);}
const Z=f(0),O=f(1),H=new F(1,2);
const min=(a,b)=>a.cmp(b)<=0?a:b,max=(a,b)=>a.cmp(b)>=0?a:b;

const ok=(x,msg)=>{if(!x)throw Error(msg)};

const sum=a=>a.reduce((x,y)=>x.add(y),Z),ab=x=>x.cmp(Z)<0?Z.sub(x):x;
const check=(x,b,msg)=>{if(x.cmp(b)<0)throw Error(msg+" "+x.str()+" < "+b.str())};
let laws=[];for(let i=0;i<=3;i++)for(let j=0;j<=3-i;j++)laws.push([new F(i,3),new F(j,3),new F(3-i-j,3)]);
let total=0,degenerate=0,stab=0,variance=0;
for(let P0 of laws)for(let P1 of laws)for(let P2 of laws){
 let P=[P0,P1,P2],x=[f(-2),Z,f(3)],m=P.map(p=>sum(p.map((v,j)=>v.mul(x[j])))),bar=sum(m).div(3);
 m=m.map(v=>v.sub(bar));x=x.map(v=>v.sub(bar));
 let mix=x.map((_,j)=>sum(P.map(p=>p[j])).div(3)),q=x.map((_,j)=>mix[j].eq(Z)?[Z,Z,Z]:P.map(p=>p[j].div(mix[j].mul(3))));
 let W=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>sum(mix.map((v,k)=>v.mul(q[k][i]).mul(q[k][j]))).mul(3)));
 let s=W.map((r,i)=>r[i]),eta=q.map(r=>sum(r.map((v,i)=>v.mul(m[i])))),U=x.map((v,j)=>v.add(eta[j].div(2))),u=sum(mix.map((v,j)=>v.mul(ab(U[j]))));
 let V=Z,B=Z,D=Z,d=[Z,Z,Z],d2=[Z,Z,Z],errM=Z;
 for(let j=0;j<3;j++)for(let k=0;k<3;k++){
  let den=Z,Mnum=Z,terms=[];for(let i=0;i<3;i++)for(let l=0;l<3;l++)if(i!==l){
   let z=P[i][j].mul(P[l][k]).div(6);den=den.add(z);Mnum=Mnum.add(z.mul(m[3-i-l]));terms.push([z,m[3-i-l]]);
  }
  if(den.eq(Z))continue;let M=Mnum.div(den);B=B.add(den.mul(ab(x[j].sub(x[k]))));V=V.add(den.mul(ab(eta[j].sub(eta[k]))));
  D=D.add(den.mul(max(Z,max(M.sub(max(x[j],x[k])),min(x[j],x[k]).sub(M)))));
  for(let i=0;i<3;i++){let z=q[j][i].sub(q[k][i]);d[i]=d[i].add(den.mul(ab(z)));d2[i]=d2[i].add(den.mul(z.mul(z)))}
  for(let [w,a] of terms)errM=errM.add(w.mul(ab(M.sub(a))));
 }
 if(B.eq(Z)){degenerate++;continue}
 for(let i=0;i<3;i++){
  let rhs=s[i].mul(2).sub(1).add(sum(W[i].map(v=>v.mul(v)))).div(3);
  ok(d2[i].eq(rhs),"variance identity");check(s[i].sub(new F(1,3)),d2[i],"variance bound");variance++;
  check(s[i].add(new F(1,2)).mul(new F(4,9)).sub(d[i]),O.sub(s[i]).div(18),"stability coefficient");stab++;
 }
 let e=sum(m.map((v,i)=>ab(v).mul(O.sub(s[i])))).mul(new F(2,3)),delta=u.mul(new F(4,3)).sub(V),h=u.sub(B.mul(new F(3,8)));
 check(delta.mul(12),e,"eta error budget");check(h.mul(64),e,"stability-to-history");
 check(e.mul(2),errM,"remaining label error");
 check(D,B.div(8).sub(h.mul(293)),"second distance");
 check(h.add(D),B.div(8*293),"combined gap");
 total++;
}
console.log("Exact three-source profiles:",total);
console.log("Zero prophet profiles:",degenerate);
console.log("Posterior variance identities/bounds:",variance);
console.log("Uniform stability inequalities:",stab);
console.log("Combined lower theorem:", "513/1172");
console.log("PASS");
