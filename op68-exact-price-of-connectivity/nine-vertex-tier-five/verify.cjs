/* No LP or generator imports. Place the certificate chunks beside this file. Run node verify.cjs */
"use strict";
const n=9, all=511, vs=[0,1,2,3,4,5,6,7,8], bits=vs.map(i=>1<<i);
const members=Array.from({length:512},(_,s)=>vs.filter(i=>(s&bits[i])!==0));
const types=[[[3,3,3],0],[[3,6],0],[[9],0],[[3,5],1],[[8],1],[[7],2],[[5],4]];
const fail=s=>{throw new Error(s)};
function audit(obj, index){
 const [cycles,p]=types[index];
 if(obj.path!==p||JSON.stringify(obj.cycles)!==JSON.stringify(cycles))fail("wrong representative");
 const a=bits.map(b=>all^b), expected=new Set();
 function edge(i,j){a[i]^=bits[j];a[j]^=bits[i];expected.add(Math.min(i,j)*n+Math.max(i,j))}
 let k=0;
 for(const c of cycles){for(let i=0;i<c;i++)edge(k+i,k+((i+1)%c));k+=c}
 for(let i=1;i<p;i++)edge(k+i-1,k+i);if(k+p!==n)fail("bad type");
 if(!Array.isArray(obj.missing)||obj.missing.length!==expected.size)fail("wrong missing-edge count");
 const actual=new Set();
 for(const e of obj.missing){
  if(!Array.isArray(e)||e.length!==2)fail("bad edge");
  const [i,j]=e;if(!Number.isInteger(i)||!Number.isInteger(j)||i<0||i>=j||j>=n)fail("bad endpoints");
  actual.add(i*n+j);
 }
 if(actual.size!==expected.size||[...actual].some(x=>!expected.has(x)))fail("wrong graph");
 const pop=members.map(x=>x.length), conn=s=>{
  let visited=s&-s,prev;
  do{prev=visited;for(const v of members[prev])visited|=a[v]&s}while(prev!==visited);
  return s!==0&&visited===s;
 };
 const cc=members.map((_,s)=>conn(s)&&conn(all^s));
 const disconnected=[];for(let s=1;s<256;s++)if(!cc[s])disconnected.push(s);
 const canonical=s=>Math.min(s,all^s);
 const roots=new Set();
 if(!Array.isArray(obj.trees)||obj.trees.length===0)fail("bad root list");
 for(const row of obj.trees){if(!Array.isArray(row)||row.length!==2)fail("bad root row");
  const s=row[0];if(!Number.isInteger(s)||s<=0||s>=256||roots.has(s)||cc[s])fail("bad root");roots.add(s);}
 // Enumerate every adjacency-preserving full permutation by backtracking.
 const perm=[],covered=new Set();let maps=0;
 function rec(i,used){
  if(i===n){maps++;for(const s of roots){
   let t=0;for(const v of members[s])t|=bits[perm[v]];covered.add(canonical(t));
  }return;}
  for(let v=0;v<n;v++){
   if((used&bits[v])||pop[a[i]]!==pop[a[v]])continue;
   let good=true;for(let j=0;j<i;j++)if(Boolean(a[i]&bits[j])!==Boolean(a[v]&bits[perm[j]])){good=false;break}
   if(!good)continue;perm[i]=v;rec(i+1,used|bits[v]);
  }
 }
 rec(0,0);
 if(covered.size!==disconnected.length||disconnected.some(s=>!covered.has(s)))fail("uncovered root");
 const path=[];let nodes=0,leaves=0,tight=0;
 function tree(root,t){
  nodes++;if(!Array.isArray(t))fail("not array");
  if(t[0]!==null){
   const s=t[0];
   if(t.length!==3||!Number.isInteger(s)||s<=0||s>=256||!cc[s])fail("bad branch");
   const i=path.length;if(path.includes(s)||path.includes(all^s))fail("repeated branch");
   path.push(s);tree(root,t[1]);path[i]=all^s;tree(root,t[2]);path.pop();return;
  }
  if(t.length!==2||!Array.isArray(t[1])||t[1].length===0)fail("bad leaf");
  let z=0n;const tax=bits.map(()=>0n);const indexes=new Set();
  for(const row of t[1]){
   if(!Array.isArray(row)||row.length!==2)fail("bad coefficient row");
   const [i,v]=row;if(!Number.isSafeInteger(i)||i<0||i>=path.length||indexes.has(i)||!Number.isSafeInteger(v)||v<=0)fail("bad coefficient");
   indexes.add(i);const w=BigInt(v);z+=w;for(const j of members[path[i]])tax[j]+=w;
  }
  const min=s=>members[s].map(i=>tax[i]).reduce((x,y)=>x<y?x:y);
  const lhs=12n*(min(root)+min(all^root)), rhs=11n*z;
  if(lhs<rhs)fail("invalid leaf bound");
  if(lhs===rhs)tight++;leaves++;
 }
 for(const [s,t] of obj.trees)tree(s,t);
 // Distinct lower-witness audit over all 255 unlabeled cuts.
 const x=vs.find(i=>pop[a[i]]===6), missing=members[all^(bits[x]|a[x])];
 if(missing.length!==2)fail("need degree-two complement vertex");
 const w=vs.map(()=>1);w[x]=w[missing[0]]=6;w[missing[1]]=0;w[w.indexOf(1)]=7;
 let u=0,c=0;
 for(let s=1;s<256;s++){const h=members[s].reduce((z,i)=>z+w[i],0), m=Math.min(h,24-h);u=Math.max(u,m);if(cc[s])c=Math.max(c,m)}
 if(u!==12||c!==11)fail("lower witness");
 return {roots:roots.size,fullRoots:disconnected.length,maps,nodes,leaves,tight};
}
function auditAll(objs){
 if(objs.length!==types.length)fail("seven files required");
 const per=objs.map(audit), sums={roots:0,fullRoots:0,nodes:0,leaves:0,tight:0};
 for(const row of per)for(const k in sums)sums[k]+=row[k];
 if(JSON.stringify(sums)!==JSON.stringify({roots:22,fullRoots:106,nodes:58418,leaves:29220,tight:26773}))fail("unexpected totals");
 return {per,sums};
}

const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function unb64(s){const a=[];for(let i=0;i<s.length;i+=4){
 const x=abc.indexOf(s[i]),y=abc.indexOf(s[i+1]),z=abc.indexOf(s[i+2]),w=abc.indexOf(s[i+3]);
 if(x<0||y<0||(z<0&&s[i+2]!=="=")||(w<0&&s[i+3]!=="="))throw Error("bad base64");
 a.push((x<<2)|(y>>4));if(z>=0)a.push(((y&15)<<4)|(z>>2));if(w>=0)a.push(((z&3)<<6)|w);
 }return a;}
function decompress(s){const nums=unb64(s.trim()), a=[];for(let i=0;i<nums.length;i++){
 const x=nums[i];if(x!==255){a.push(String.fromCharCode(x));continue;}
 if(i+3>=nums.length)throw Error("short token");
 const d=(nums[++i]<<8)|nums[++i],l=nums[++i]+5;
 if(d<=0||d>a.length)throw Error("bad distance");
 for(let j=0;j<l;j++)a.push(a[a.length-d]);
 }return a.join("");}

if(require.main===module){
 const fs=require("node:fs"), join=require("node:path").join;
 const chunks=[2,4,2,4,2,2,4];
 const objs=chunks.map((n,i)=>JSON.parse(decompress(Array.from({length:n},(_,j)=>fs.readFileSync(join(__dirname,"cert-"+i+"-"+j+".txt"),"utf8").trim()).join(""))));
 console.log(JSON.stringify(auditAll(objs),null,2));
}
