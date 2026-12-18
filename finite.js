function check(t) {
  const n=t.length, V=t.map((_,i)=>i);
  const assert=p=>{if(!p)throw Error("failed check")};
  const mul=(a,b)=>t[a][b];
  const O=V.map(a=>[...new Set(t[a])]);
  const I=V.map(b=>[...new Set(V.map(a=>mul(a,b)))]);
  const C=(b,c)=>V.filter(y=>mul(b,y)===c);
  const D=(a,b)=>V.filter(w=>mul(w,b)===a);
  const q=V.map(b=>C(b,O[b][0]).length);
  const Q=Math.max(...q), m=n/Q;
  let bad=0,extreme=0,strict=0;
  for(const x of V)for(const y of V)for(const z of V)
    assert(mul(mul(y,x),mul(x,mul(z,y)))===x);
  for(const b of V){
    assert(q[b]*O[b].length===n);
    for(const c of O[b]){
      assert(I[c].includes(b) && C(b,c).length===q[b]);
      for(const v of O[b])assert(I[b].some(a=>mul(a,c)===b&&mul(a,v)===b));
    }
    for(const a of I[b])assert(O[a].includes(b)&&D(a,b).length===q[b]);
    const loose=I[b].filter(a=>q[a]<O[b].length);
    const best=Math.max(...loose.map(a=>q[a]));
    assert((loose.length===0)===(q[b]===Q));
    if(!loose.length)for(const u of I[b].concat(O[b]))assert(q[u]===m);
    for(const a of I[b])for(const c of O[b]){
      const h=mul(a,c);
      const first=D(a,b),second=C(b,c).map(d=>mul(d,a));
      const target=new Set(D(a,h));
      assert(C(b,c).every(d=>mul(c,mul(d,a))===d));
      assert(first.concat(second).every(e=>target.has(e)));
      if(h===b)continue;
      bad++;
      const union=new Set(first.concat(second));
      assert(union.size===2*q[b] && q[h]>=2*q[b]);
      if(q[h]>2*q[b])strict++;
      if(q[a]===best){
        extreme++;
        assert(union.size===target.size && q[h]===2*q[b]);
      }
    }
    assert(Number.isInteger(Math.log2(Q/q[b])));
  }
  assert(Number.isInteger(m)&&Number.isInteger(Math.log2(n/(m*m))));
  return {n,m,Q,bad,extreme,strict};
}
function enumerate(n){
  const V=Array.from({length:n},(_,i)=>i);
  const t=V.map(()=>V.map(()=>-1));
  const cells=V.flatMap(x=>V.map(y=>[x,y]));
  cells.sort(([x,y],[u,v])=>Math.max(x,y)-Math.max(u,v));
  let models=0;
  function consistent(){
    for(const x of V)for(const y of V){
      const a=t[y][x]; if(a<0)continue;
      for(const z of V){
        const b=t[z][y]; if(b<0)continue;
        const c=t[x][b]; if(c<0)continue;
        if(t[a][c]>=0&&t[a][c]!==x)return false;
      }
    }
    return true;
  }
  function visit(k){
    if(k===cells.length){check(t);models++;return}
    const [x,y]=cells[k];
    for(const u of V){t[x][y]=u;if(consistent())visit(k+1)}
    t[x][y]=-1;
  }
  visit(0);return models;
}
function table(n,f){
  return Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>f(x,y)));
}
const central=m=>table(m*m,(x,y)=>(x%m)*m+Math.floor(y/m));
const cube=k=>table(2**k,(x,y)=>(2**k-1)^(x&y));
const rot=x=>((x<<1)&31)|(x>>4),inv=x=>(x>>1)|((x&1)<<4);
const twist=table(32,(x,y)=>31^(inv(x)&rot(y)));
function product(A,B){
  const m=B.length;
  return table(A.length*m,(x,y)=>A[Math.floor(x/m)][Math.floor(y/m)]*m+B[x%m][y%m]);
}
for(let n=1;n<=4;n++)console.log(JSON.stringify([n,enumerate(n)]));
for(const t of [central(3),cube(4),twist,product(central(3),cube(2)),product(central(2),twist)])
  console.log(JSON.stringify(check(t)));

// A lift of the NAND cube with a changed transition at the all-ones label.
// A vertex consists of a k-bit label and two auxiliary bits (i,j).
// On a distinguished path the two consecutive transitions cannot both
// use the changed rule. Find the unique auxiliary midpoint by enumeration.
function switched(k){
  const top=(1<<k)-1, n=4*(top+1);
  function edge(x,y){
    const u=x>>2,v=y>>2,i=(x>>1)&1,j=x&1,s=(y>>1)&1,t=y&1;
    return (u|v)===top && s===(j^((u===top && v===top)?i&t:0));
  }
  const T=table(n,(x,y)=>{
    const mid=top^((x>>2)&(y>>2));
    const choices=[0,1,2,3].map(r=>4*mid+r).filter(z=>edge(x,z)&&edge(z,y));
    if(choices.length!==1)throw Error("lift does not choose a unique midpoint");
    return choices[0];
  });
  const V=T.map((_,i)=>i);
  const O=T.map(row=>new Set(row));
  for(const x of V)for(const y of V)
    if(O[x].has(y)!==edge(x,y))throw Error("transition missing from product graph");
  // Isomorphism invariant on vertices with the most distinct row outputs.
  const degree=Math.max(...O.map(S=>S.size));
  const H=V.filter(v=>O[v].size===degree);
  const counts=H.flatMap(x=>H.map(y=>H.filter(z=>O[x].has(z)&&O[z].has(y)).length));
  if(H.length!==4||!counts.includes(0)||!counts.includes(2))
    throw Error("missing obstruction to a product of the benchmark families");
  return {switchedBits:k,...check(T),twoStepCounts:[...new Set(counts)].sort()};
}
for(const k of [1,2,3,4])console.log(JSON.stringify(switched(k)));
