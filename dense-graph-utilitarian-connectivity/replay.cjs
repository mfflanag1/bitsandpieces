'use strict';
const assert=require('node:assert/strict');
function* types(total, index=0, current=[]) {
  const size = Math.floor(index/2) + 1, cycle = !!(index%2);
  if(!total){yield current;return;}
  if(size>total)return;
  yield* types(total,index+1,current);
  if(!cycle || size>=3)yield* types(total-size,index,[...current,[size,cycle]]);
}
let graphs=0, roots=0, partitions=0, witnesses=0, byOrder={};
for(let n=8;n<=12;n++)for(const spec of types(n)){
  const c4=spec.some(([m,c])=>c&&m===4);
  if(n<10&&c4)continue;
  const maxDeg=spec.some(([m])=>m>=3)?2:spec.some(([m])=>m===2)?1:0;
  let k=n-(c4?4:maxDeg===2?3:2);
  const full=(1<<n)-1, f=Array(n).fill(0);
  let s=0;
  const edge=(i,j)=>{f[i]|=1<<j;f[j]|=1<<i;};
  for(const [m,cycle] of spec){
    for(let i=s;i<s+m-1;i++)edge(i,i+1);
    if(cycle)edge(s,s+m-1);
    s+=m;
  }
  const g=f.map((v,i)=>full^v^(1<<i)), conn=new Uint8Array(full+1);
  const verts=Array.from({length:n},(_,i)=>i), pop=v=>v.toString(2).replace(/0/g,'').length;
  for(let a=1;a<=full;a++){
    let front=a&-a, seen=front;
    while(front){
      const b=front&-front;
      front^=b;
      const newV=g[Math.log2(b)]&a&~seen;
      front|=newV;seen|=newV;
    }
    conn[a]=+(seen===a);
  }
  for(let a=1;a<full;a++){
    partitions++;
    if(conn[a])continue;
    roots++;
    const b=full^a;
    assert(conn[b]);
    const good=verts.flatMap(i=>{
      const v=1<<i;
      return (v&b)&&conn[a|v]&&conn[b^v]?[v]:[];
    });
    const rem=b^good.reduce((x,y)=>x|y,0);
    const extra=pop(rem)===2&&conn[a|rem]&&conn[b^rem]?1:0;
    assert(good.length+extra>=k);
  }
  graphs++;
  byOrder[n]=(byOrder[n]||0)+1;
  if(!maxDeg)continue;
  let u=-1,v=-1;
  if(c4){
    let a=0;
    for(const [m,c] of spec){if(m===4&&c)break;a+=m;}
    u=a;v=a+1;
  }else{
    u=verts.find(i=>pop(f[i])===maxDeg);
    v=Math.log2(f[u]&-f[u]);
  }
  const root=(1<<u)|(1<<v), c=g[u]&g[v], counts=pop(c);
  const val2=verts.map(i=>(1<<i)&root?0:(1<<i)&c?2:(!c4&&counts===k-1?1:0));
  assert.equal(val2.reduce((x,y)=>x+y,0),2*k);
  let best=0;
  for(let a=1;a<full;a++)if(conn[a]&&conn[full^a]){
    const score=pop(a&root)*k+val2.reduce((tot,val,i)=>tot+((a>>i&1)?0:val),0);
    best=Math.max(best,score);
  }
  assert.equal(best,4*k-2);
  witnesses++;
}
console.log(JSON.stringify({graphs,byOrder,partitions,roots,witnesses},null,2));
