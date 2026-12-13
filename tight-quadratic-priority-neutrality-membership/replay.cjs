"use strict";
const assert=require("node:assert/strict");
const array=n=>Array.from({length:n},(_,i)=>i);
const rev=perm=>{const out=[];perm.forEach((h,i)=>{if(h>=0)out[h]=i});return out};
const independent=(idx)=>({before:idx.flatMap(i=>[[2*i,2*i],[2*i+1,2*i+1]]),after:idx.flatMap(i=>[[2*i,2*i+1],[2*i+1,2*i]])});
function solve(P,H,ipda,top,studentRot,legal,mu, audit){
  const rot=studentRot.map(R=>({before:R.after,after:R.before})); // inverse orientations
  const n=P.length,N=rot.length, nodes=N+2*n;
  const rankA=P.map((row,d)=>Array.from({length:n+1},(_,h)=>h===n?row.length:(row.includes(h)?row.indexOf(h):n+1))),rankH=H.map(rev), ia=rev(mu);
  const idx=h=>h<0?n:h;
  if(mu.some((h,d)=>rankA[d][idx(h)]>rankA[d][idx(ipda[d])] || (h!==-1&&!legal[d][h])))return false;
  for(let d=0;d<n;++d) for(let h=0;h<n;++h)
    if(legal[d][h]&&rankA[d][h]<rankA[d][idx(mu[d])]&&(ia[h]===undefined||rankH[h][d]<rankH[h][ia[h]]))return false;
  const arr=Array.from({length:n},()=>Array(n).fill(-1));
  const up=arr.map(r=>r.slice()),down=arr.map(r=>r.slice());
  const P1=[],P2=[],jset=[];
  const S=rot.map(R=>{const [d,h]=R.after[0];return rankA[d][mu[d]]<=rankA[d][h]});
  rot.forEach((R,i)=>{
    const oldSeats=new Map(R.before.map(([d,h])=>[h,d]));
    const oldPeople=new Map(R.before);
    for(const [d,h] of R.after){
      assert.equal(arr[d][h],-1); arr[d][h]=i;
      const oldH=oldPeople.get(d),oldD=oldSeats.get(h);
      assert.ok(rankA[d][h]<rankA[d][oldH]);
      assert.ok(rankH[h][oldD]<rankH[h][d]);
      assert.equal(rankA[d][mu[d]]<=rankA[d][h],S[i]);
      for(let j=rankA[d][h]+1;j<rankA[d][oldH];++j){
        const g=P[d][j];assert.equal(up[d][g],-1);up[d][g]=i;
      }
      for(let j=rankH[h][oldD]+1;j<rankH[h][d];++j){
        const e=H[h][j];assert.equal(down[e][h],-1);down[e][h]=i;
      }
    }
  });
  for(let i=0;i<N;++i)for(const [d,h] of rot[i].before)
    if(arr[d][h]>=0)P1.push([i,arr[d][h]]);
  const marked=Array(n).fill(false);
  const adj=Array.from({length:nodes},()=>[]), revAdj=adj.map(r=>r.slice());
  const add=(x,y)=>{adj[x].push(y);revAdj[y].push(x)};
  for(let d=0;d<n;++d){
    const u=N+d;
    if(top[d]>=0)add(u,N+n+top[d]);
    for(let h=0;h<n;++h){
      const hd=N+n+h;
      if(up[d][h]>=0){
        add(hd,up[d][h]);
        if(down[d][h]>=0)P2.push([down[d][h],up[d][h]]);
      }
      if(rankA[d][h]<rankA[d][idx(top[d])]){
        add(hd,u);
        if(down[d][h]>=0){jset.push([down[d][h],u]);if(S[down[d][h]])marked[d]=true;}
      }
    }
  }
  rot.forEach((R,i)=>{if(!S[i])for(const [,h] of R.before)add(i,N+n+h)});
  for(const [x,y] of [...P1,...P2,...jset])add(x,y);
  audit.types[0]+=P1.length;audit.types[1]+=P2.length;audit.types[2]+=jset.length;
  // Kosaraju on the compressed active graph; these fixture graphs are tiny.
  const used=Array(nodes).fill(false), order=[];
  function dfs(v){if(used[v])return;used[v]=true;adj[v].forEach(dfs);order.push(v)}
  array(nodes).forEach(dfs);
  const comp=Array(nodes).fill(-1),sizes=[];
  function back(v,i){if(comp[v]>=0)return;comp[v]=i;++sizes[i];revAdj[v].forEach(w=>back(w,i))}
  for(const v of order.reverse())if(comp[v]<0){sizes.push(0);back(v,sizes.length-1)}
  const cyc=marked.some((m,d)=>m&&(sizes[comp[N+d]]>1 || adj[N+d].includes(N+d)));
  // Independent post-construction control: directly use explicit uncompressed movement edges.
  const direct=Array.from({length:N+n},()=>[]);
  for(let x=0;x<N+n;++x)if(x>=N||!S[x]){
    const schools=x>=N?(top[x-N]===-1?[]:[top[x-N]]):rot[x].before.map(([,h])=>h);
    for(const h of schools)for(let d=0;d<n;++d){
      if(up[d][h]>=0)direct[x].push(up[d][h]);
      if(rankA[d][h]<rankA[d][idx(top[d])])direct[x].push(N+d);
    }
  }
  for(const [x,y] of [...P1,...P2,...jset])direct[x].push(y);
  const returns=x=>{const work=[...direct[x]],vis=new Set();while(work.length){const y=work.pop();if(y===x)return true;if(!vis.has(y)){vis.add(y);work.push(...direct[y]);}}return false};
  assert.equal(cyc,marked.some((m,d)=>m&&returns(N+d)));
  if(cyc)++audit.cycles;
  return !([...P1,...P2].some(([x,y])=>S[x]&&!S[y])||cyc);
}
function test(P,H,ipda,top,rot,legal,expected){
  const n=P.length, rankA=P.map(row=>Array.from({length:n+1},(_,h)=>h===n?row.length:(row.includes(h)?row.indexOf(h):n+1))),rankH=H.map(rev);
  const idx=h=>h<0?n:h;
  const seen=[];
  function visit(i,used,mu){
    if(i===n){seen.push(mu.slice());return}
    for(const h of [...P[i],-1])if(rankA[i][idx(h)]<=rankA[i][idx(ipda[i])]&&(h===-1||!(used&(1<<h)))){
      mu.push(h);visit(i+1,h===-1?used:used|(1<<h),mu);mu.pop();
    }
  }
  visit(0,0,[]);
  const violations=seen.map(mu=>{const a=rev(mu);return P.map((ls,i)=>ls.some(h=>rankA[i][h]<rankA[i][idx(mu[i])]&&(a[h]===undefined||rankH[h][i]<rankH[h][a[h]])))});
  const direct=(mu,j)=>!seen.some((nu,k)=>mu.some((h,d)=>violations[j][d]&&rankA[d][idx(nu[d])]<rankA[d][idx(h)])&&!mu.some((h,d)=>violations[k][d]&&rankA[d][idx(nu[d])]>rankA[d][idx(h)]));
  const studentRot=rot.map(R=>({before:R.after,after:R.before}));
  const audit={types:[0,0,0],cycles:0};let passed=0;
  seen.forEach((mu,j)=>{const got=solve(P,H,ipda,top,studentRot,legal,mu,audit);assert.equal(got,direct(mu,j));if(got)++passed;});
  assert.equal(passed,expected);console.log(JSON.stringify({n,candidates:seen.length,passed,...audit}));
}
function completed(M){return M.map(row=>[...row,...array(M.length).filter(x=>!row.includes(x))])}
function paired(k,mode){
  const z=2*(k+1), n=z+(mode==="cycle"?1:0), P=[],H=[],L=[];
  for(let i=0;i<=k;++i){
    P[2*i]=[2*i+1,...(mode==="cycle"?(i===0?[]:i===1?[z]:[2*(i-1)]):(i===1?[0]:[])),2*i];
    P[2*i+1]=[2*i,2*i+1];
    H[2*i]=[2*i,...(i===0?[mode==="cycle"?z:2]:[]),2*i+1];H[2*i+1]=[2*i+1,2*i];
    L[2*i]=array(n).map(h=>h===2*i||h===2*i+1);L[2*i+1]=L[2*i];
  }
  if(mode==="cycle"){P[z]=[0,2*k,z];H[z]=[z];L[z]=array(n).map(h=>h===z);}
  return [completed(P),completed(H),array(n),array(n).map(i=>i===z?z:i^1),array(k+1).map(i=>independent([i])),L,mode==="cycle"?(1<<(k+1))-1:3];
}
test(...paired(2,"cycle"));
test(...paired(3,"cycle"));
test(...paired(1,"precedence"));
{
 const n=3,I=array(n), pref=I.map(i=>[(i+2)%n,(i+1)%n,i]);
 const pri=I.map(i=>[i,(i+2)%n,(i+1)%n]);
 const rot=I.slice(0,2).map(j=>({before:I.map(d=>[d,(d+j)%n]),after:I.map(d=>[d,(d+j+1)%n])}));
 test(pref,pri,I,I.map(i=>(i+2)%n),rot,I.map(()=>I.map(()=>true)),3);
}

// Add a marked but permanently unmatched terminal, and one empty school.
{
 const [P,H,ipda,top,rot,L]=paired(2,"cycle");
 const n=P.length;
 const PP=P.map((row,d)=>row.slice(0,d===0?2:d===n-1?3:(d%2===1?2:3)));PP.push([0]);
 const HH=H.map(row=>[...row,n]);HH[0]=[0,n,...HH[0].filter(x=>x!==0&&x!==n)];HH.push(array(n+1));
 const LL=L.map(row=>[...row,false]);LL.push(Array(n+1).fill(false));
 test(PP,HH,[...ipda,-1],[...top,-1],rot,LL,7);
}

function testLower(m){
  const k=m/2,I=array(m),op=(x,y)=>(x<k)!==(y<k);
  const prefs=I.map(i=>[...I.filter(j=>op(i,j)),i,...I.filter(j=>j!==i&&!op(i,j))]).map(rev);
  const Q=I.map(i=>[...I.filter(j=>j!==i&&!op(i,j)),i,...I.filter(j=>op(i,j))]);
  const viol=(d,mu,prior)=>I.some(h=>prefs[d][h]<prefs[d][mu[d]]&&prior[h].indexOf(d)<prior[h].indexOf(mu.indexOf(h)));
  assert.ok(I.every(d=>!viol(d,I,Q)));
  let transpositions=0;
  for(let h=0;h<m;++h)for(let x=0;x<k-1;++x)for(let y=k;y<m;++y){
    const W=Q.slice();W[h]=Q[h].slice();
    const d=W[h][y];[W[h][x],W[h][y]]=[W[h][y],W[h][x]];
    assert.ok(viol(d,I,W));
    const mu=I.slice();[mu[d],mu[h]]=[mu[h],mu[d]];
    assert.ok(I.every(i=>prefs[i][mu[i]]<=prefs[i][i]));
    assert.ok(prefs[d][mu[d]]<prefs[d][d]&&prefs[h][mu[h]]<prefs[h][h]);
    assert.equal(I.filter(p=>W[h][p]!==Q[h][p]).length,2);
    assert.equal(I.filter(p=>W[h].indexOf(p)!==Q[h].indexOf(p)).length,2);
    ++transpositions;
  }
  assert.equal(transpositions,m*k*(k-1));
  console.log(JSON.stringify({lowerBound:m,transpositions}));
}
testLower(4);testLower(6);

