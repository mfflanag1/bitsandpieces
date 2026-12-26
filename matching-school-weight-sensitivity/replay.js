"use strict";
const assert=(v,m)=>{if(!v)throw Error(m)};
function abs(a){return a<0n?-a:a}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
class Q{
 constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}
 add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
 sub(x){return new Q(this.a*x.b-x.a*this.b,this.b*x.b)}
 mul(x){return new Q(this.a*x.a,this.b*x.b)}
 div(x){return new Q(this.a*x.b,this.b*x.a)}
 cmp(x){let v=this.a*x.b-x.a*this.b;return v<0n?-1:v>0n?1:0}
 pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))}
 str(){return this.a+"/"+this.b}
}
const q=(a,b=1)=>new Q(a,b),one=q(1),zero=q(0);
function mx(a,b){if(a===null||b===null)return null;return a.cmp(b)>=0?a:b}
function min(a,b){if(a===null)return b;if(b===null)return a;return a.cmp(b)<=0?a:b}
function audit(w,R,C,mode){
 const n=w.length,m=R.length;let best=null,total=0,finite=0;
 for(let mask=0;mask<(m+1)**n;mask++){
  let p=mask,x=[];for(let i=0;i<n;i++){x.push(p%(m+1));p=Math.floor(p/(m+1))}
  let S=Array.from({length:m},(_,s)=>x.map((v,i)=>v===s?i:-1).filter(i=>i>=0));
  if(S.some((v,s)=>v.length>C[s]))continue;total++;
  let load=S.map((a,s)=>a.reduce((u,i)=>u.add(w[i][s]),zero));let v=one;
  for(let i=0;i<n;i++)for(let s=0;s<m;s++)if(s!==x[i]){
   let J=[];if(S[s].length<C[s])J.push(-1);if(mode==="envy"||S[s].length===C[s])for(let j of S[s])if(j>i)J.push(j);
   for(let j of J){
    if(x[i]===m){v=null;break}
    let l=load[s].add(w[i][s]);if(j>=0)l=l.sub(w[j][s]);
    let Unew=R[s].mul(w[i][s]).div(l),Uold=R[x[i]].mul(w[i][x[i]]).div(load[x[i]]);
    v=mx(v,Unew.div(Uold));
   }
   if(v===null)break;
  }
  if(v!==null)finite++;best=min(best,v);
 }
 assert(best!==null,"no finite factor");return {best,total,finite}
}
function diameter(w,m){let n=w.length,D=one;for(let s=0;s<m;s++)for(let t=0;t<m;t++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)D=mx(D,w[i][t].mul(w[j][s]).div(w[i][s].mul(w[j][t])));return D}
let seed=20261226;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let cases=0,assignments=0,edgeCycles=0,extremal=0,gap=0,family=0,limits=0;
for(let trial=0;trial<240;trial++){
 let n=1+rng(5),m=2+rng(2),w=Array.from({length:n},()=>Array(m));
 for(let s=0;s<m;s++){let x=1+rng(3);for(let i=n-1;i>=0;i--){x+=rng(5);w[i][s]=q(x)}}
 let R=Array.from({length:m},()=>q(1+rng(7),1+rng(4))),C=Array.from({length:m},()=>1+rng(n));
 let D=diameter(w,m),a=audit(w,R,C,"envy");assignments+=a.total;cases++;
 assert(a.best.pow(m).cmp(D.pow(m-1))<=0,"scaling bound "+trial+" "+a.best.str()+" D="+D.str());
 let M=Array.from({length:m},(_,s)=>Array.from({length:m},(_,t)=>w.reduce((x,v)=>mx(x,v[t].div(v[s])),zero)));
 for(let s=0;s<m;s++)for(let t=s+1;t<m;t++){assert(M[s][t].mul(M[t][s]).cmp(D)<=0,"cycle2");edgeCycles++}
 if(m===3)for(let s1 of [1,2]){let s2=3-s1;assert(M[0][s1].mul(M[s1][s2]).mul(M[s2][0]).cmp(D.pow(2))<=0,"cycle3");edgeCycles++}
}
const w=[[q(5),q(6)],[q(2),q(5)],[q(1),q(1)]],C=[3,2],U=q(36,55),L=q(15,22);
for(let a=1;a<=200;a++)for(let b of [40,100]){
 let r=q(a,b),ans=audit(w,[r,one],C,"stable").best;
 let expected=(r.cmp(U)>0&&r.cmp(L)<0)?min(r.div(U),L.div(r)):one;
 assert(ans.cmp(expected)===0,"fixture "+r.str()+" "+ans.str()+" expected "+expected.str());gap++;
}
assert(audit(w,[q(2,3),one],C,"stable").best.str()==="55/54","three example");
for(let t=2;t<=200;t++){
 let T=q(t),a=T.add(one),x=T.add(q(1,4)),c=q(3*t),U=x.div(x.add(T)).mul(a.add(c)).div(a),L=T.add(c).sub(one).div(x.add(T)),r=U.add(L).div(q(2));assert(L.cmp(r)>0&&r.cmp(U)>0,"rational gap");
 assert(a.add(c).div(r.mul(T.add(one))).cmp(one)>0,"low entry");
 assert(x.div(x.add(one)).mul(a.add(c).sub(one)).div(r.mul(a)).cmp(one)>0,"high entry");
 family++;
}
for(let D of [q(6,5),q(3,2),q(9,5),q(2)])for(let k of [5,10,20,40,80,160]){
 let x=one.add(q(1,k)),l=q(1,k),a=D.mul(x),C=q(k*k);
 let U=x.div(x.add(one)).mul(a.add(C)).div(a),L=one.add(C).sub(l).div(x.add(one)),r2=U.mul(L),z2=L.div(U);if(z2.cmp(one)<=0)continue;
 let low2=a.add(C).div(one.add(l)).pow(2).div(r2);
 let high2=x.div(x.add(l)).mul(a.add(C).sub(l)).div(a).pow(2).div(r2);
 assert(z2.cmp(D)<0,"lower ratio <=D");assert(low2.cmp(z2)>0,"low gain");
 if(D.cmp(q(2))<0&&k>=20)assert(high2.cmp(z2)>0,"high gain beyond z");
 limits++;
}
for(let m=2;m<=8;m++){
 // Powers of base 2: common scale student i chosen to separate weights, cyclic increments m-1 or -1.
 let w=Array.from({length:m},(_,i)=>{let z=(m-i)*2*m;let a=[new Q(2n**BigInt(z))];for(let s=0;s<m-1;s++){z+=(s===i?m-1:-1);a.push(new Q(2n**BigInt(z)))}return a});
 let D=diameter(w,m);assert(D.cmp(q(2**m))===0,"sharp D");
 let P=one;for(let s=0;s<m;s++){let t=(s+1)%m,M=w.reduce((x,v)=>mx(x,v[t].div(v[s])),zero);P=P.mul(M)}
 assert(P.cmp(D.pow(m-1))===0,"sharp cycle");extremal++;
}
console.log("PASS "+JSON.stringify({cases,assignments,edgeCycles,extremal,gap,family,limits}));
