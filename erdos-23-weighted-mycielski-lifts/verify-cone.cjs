"use strict";
const assert=(x,m)=>{if(!x)throw Error(m);};
const cycle=n=>({n,E:Array.from({length:n},(_,i)=>[i,(i+1)%n])});
function lift(G){const {n,E}=G;return {n:2*n+1,E:[...E,...E.flatMap(([i,j])=>[[i,j+n],[i+n,j]]),...Array.from({length:n},(_,i)=>[n+i,2*n])]};}
const sum=A=>A.reduce((x,y)=>x+y,0n);
const eWeight=(G,w)=>sum(G.E.map(([i,j])=>w[i]*w[j]));
const cutCost=(G,w,x)=>sum(G.E.map(([i,j])=>x[i]===x[j]?w[i]*w[j]:0n));
function isTriangleFree(G){let A=Array.from({length:G.n},()=>new Set());for(const [i,j] of G.E){A[i].add(j);A[j].add(i);}return G.E.every(([i,j])=>[...A[i]].every(k=>!A[j].has(k)));}
const G0=cycle(5),G1=lift(G0),G2=lift(G1);
assert([G0,G1,G2].every(isTriangleFree),"triangle-free templates");
function backwards(w){let n=(w.length-1)/2,p=w.slice(0,n),q=w.slice(n,2*n),a=w[2*n],s=p.map((x,i)=>x+q[i]);return{p,q,a,s};}
function liftSign(x,q){const Q=sum(q),z0=sum(q.filter((_,i)=>x[i]===0));return [...x,...x,z0<=Q-z0?0:1];}
function liftProof(G,H,w,W,x){
 const {p,q,a,s}=backwards(W),S=sum(s),Q=sum(q);
 assert(s.every((z,i)=> z===w[i]),"base weights");
 assert(q.every((z,i)=>100n*z>=49n*s[i])&&100n*Q<=51n*S&&250n*a<=13n*S,"weight box");
 assert(25n*cutCost(G,s,x)<=S*S,"base cut");
 const X=liftSign(x,q),m=cutCost(H,W,X),cl=sum(q.filter((_,i)=>x[i]===X.at(-1)));
 const saved=sum(G.E.map(([i,j])=>x[i]===x[j]?q[i]*q[j]:0n));
 assert(m===cutCost(G,s,x)-saved+a*cl,"literal lift identity");
 assert(25n*m<=sum(W)**2n,"sharp cut");
 return X;
}
function baseSign(w){
 let e=G0.E.map(([a,b])=>w[a]*w[b]);let k=e.indexOf(e.reduce((a,b)=>a<b?a:b)),out=[];
 for(let t=0;t<5;t++)out[(k+1+t)%5]=t%2;
 assert(cutCost(G0,w,out)===e[k],"minimum edge cut");
 return out;
}
const w0=[20n,20n,20n,20n,20n],w1=[...w0,...w0,10n],w2=[...w1,...w1,21n];
let x0=baseSign(backwards(backwards(w2).s).s),x1=liftProof(G0,G1,backwards(backwards(w2).s).s,backwards(w2).s,x0),x2=liftProof(G1,G2,backwards(w2).s,w2,x1);
assert(sum(w2)===441n&&eWeight(G2,w2)===25410n&&cutCost(G2,w2,x2)===6690n,"nominal cut counts");
let perturbations=0;
for(let i=0;i<w2.length;i++)for(const sign of [-1n,1n]){
 const W=w2.map((w,j)=>w*(1000n+(i===j?sign:0n)));
 const A=backwards(W).s,B=backwards(A).s,Y=liftProof(G0,G1,B,A,baseSign(B));liftProof(G1,G2,A,W,Y);
 perturbations++;
}
let pnum=2n*eWeight(G2,w2),pden=sum(w2)**2n;
assert(pnum*999n**2n*5000n > pden*1001n**2n*1243n,"entire box above lower density cutoff");
assert(pnum*1001n**2n*10000n < pden*999n**2n*3197n,"entire box below upper density cutoff");
// Worst-case transfer cone slack θ²+(2−25 η/2)t+t² at θ=.49, η=.51, t=.052.
const D=1000000n,k=100n,A=13n,B=250n;
const scaled=2401n*100n+2n*A*D/B+A*A*D/(B*B)-25n*51n*A*D/(2n*k*B);
assert(scaled===15304n,"exact worst-case transfer slack");
console.log({nominalN:"441",nominalEdges:"25410",constructiveCut:"6690",perturbations,coneSlack:"15304/1000000"});
