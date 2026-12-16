import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const edges = [4,5,6,7,13,15,16,17,23,24,26,27,36,37,45,47,57,67]
  .map(e=>[Math.trunc(e/10),e%10]);
const full = 255;
function conn(mask) {
  if (!mask) return false;
  let seen=mask & -mask;
  for (;;) {
    const old=seen;
    for (const [u,v] of edges) {
      if ((seen & 1<<u) && (mask & 1<<v)) seen|=1<<v;
      if ((seen & 1<<v) && (mask & 1<<u)) seen|=1<<u;
    }
    if (old===seen) return seen===mask;
  }
}
const good=new Set(), bad=new Set();
for(let m=1;m<255;m+=2) (conn(m)&&conn(full^m)?good:bad).add(m);
const proof=JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
assert.deepEqual(Object.keys(proof).map(Number).sort((a,b)=>a-b),[...bad]);
const ids=[0,1,2,3,4,5,6,7];
let nodes=0,leaves=0;
for(const a of bad) {
  const queue=[[proof[a],0n]];
  while(queue.length) {
    const [node,path]=queue.pop(); nodes++;
    if('branch' in node) {
      const m=node.branch, other=full^m;
      assert.ok(good.has(m)&&node.children.length===2);
      const l=1n<<BigInt(m),r=1n<<BigInt(other);
      assert.equal(path&(l|r),0n);
      queue.push([node.children[0],path|l],[node.children[1],path|r]);
    } else {
      assert.ok(node.dual.length>0);leaves++;
      const D=node.dual.reduce((x,t)=>x*BigInt(t[2]),1n);
      const c=new Array(8).fill(0n);
      let sum=0n;
      for(const [m,num,den] of node.dual) {
        assert.ok(m>0&&m<full&&Number.isSafeInteger(num)&&Number.isSafeInteger(den)&&num>0&&den>0);
        assert.ok(path&(1n<<BigInt(m)));
        const w=BigInt(num)*(D/BigInt(den));sum+=w;
        for(const i of ids) if(m&1<<i)c[i]+=w;
      }
      assert.equal(sum,D);
      // Equivalent independent check: every across-root pair covers at least 13/15.
      for(const i of ids)for(const j of ids)
        if((a&1<<i)&&!(a&1<<j))assert.ok(15n*(c[i]+c[j])>=13n*D);
    }
  }
}
const weights=[5,5,5,1,1,1,12,0];
function score(mask){
  const s=ids.reduce((a,i)=>a+(mask&1<<i?weights[i]:0),0);
  return Math.min(s,30-s);
}
assert.equal(Math.max(...[...good,...bad].map(score)),15);
assert.equal(Math.max(...[...good].map(score)),13);
console.log('Independent BigInt replay:',good.size,'connected cuts,',bad.size,'disconnected cuts,',nodes,'nodes,',leaves,'leaves; exact 15/13.');
