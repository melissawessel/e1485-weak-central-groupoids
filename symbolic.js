// Terms are variables or ordered pairs. M(x,y) denotes x star y.
const M=(x,y)=>[x,y];
function derive(assumptions, instances, goals){
  const ids=new Map(), pairs=[], parent=[];
  function id(t){
    const key=JSON.stringify(t);
    if(ids.has(key))return ids.get(key);
    const args=Array.isArray(t)?t.map(id):null;
    const n=parent.length;
    ids.set(key,n);parent.push(n);
    if(args)pairs.push([n,...args]);
    return n;
  }
  function root(i){while(parent[i]!==i)i=parent[i];return i}
  function merge(i,j){
    const u=root(i),v=root(j);
    if(u===v)return false;
    parent[u]=v;return true;
  }
  for(const [u,v] of assumptions)merge(id(u),id(v));
  // The only algebraic axiom used.
  for(const [x,y,z] of instances)
    merge(id(x),id(M(M(y,x),M(x,M(z,y)))));
  const queries=goals.map(([u,v])=>[id(u),id(v)]);
  // Close equality under application of the binary operation.
  let changed=true;
  while(changed){
    changed=false;
    const seen=new Map();
    for(const [n,l,r] of pairs){
      const k=root(l)+","+root(r);
      if(seen.has(k)){if(merge(n,seen.get(k)))changed=true}
      else seen.set(k,n);
    }
  }
  return queries.filter(([i,j])=>root(i)===root(j)).length;
}
function prove(label, assumptions, instances, goals){
  const proved=derive(assumptions,instances,goals);
  if(proved!==goals.length)throw Error("failed identity in "+label);
  // New union-find, same hypotheses and goals, no instances of E1485.
  // A control is effective if at least one goal is no longer derivable.
  const without=derive(assumptions,[],goals);
  if(without===goals.length)throw Error("ineffective negative control in "+label);
  console.log(JSON.stringify({label,goals:goals.length,proved,withoutAxiom:without}));
}
// Each helper only lists substitutions (x,y,z) into the original law.
function left(u,z,x){
  const h=M(z,z),k=M(z,h);
  return [[z,z,z],[u,k,h],[x,M(u,z),M(k,u)]];
}
const right=(w,v,x)=>[[x,v,w]];
const [a,b,c,d,e,i,j,p,r,t,w,x,y,z]="abcdeijprtwxyz";
const h=M(z,z),k=M(z,h);
prove("forward edge",[[b,M(a,z)]],left(a,z,x),[
  [a,M(M(k,a),b)],[M(M(b,x),M(x,a)),x]]);
const f=M(w,w);
prove("reverse edge",[[a,M(w,b)]],[[w,w,w],...left(f,M(w,f),b),...right(w,b,x)],[
  [b,M(a,M(b,f))],[M(M(b,x),M(x,a)),x]]);
prove("fiber forward",[[M(a,c),b],[M(b,y),c]],
  [...right(b,y,a),...left(a,c,y)],[
  [M(M(y,a),b),a],[M(c,M(y,a)),y]]);
prove("fiber inverse",[[M(a,c),b],[M(w,b),a]],
  [...left(w,b,c),...right(a,c,w)],[
  [M(b,M(c,w)),c],[M(M(c,w),a),w]]);
prove("common neighbor",[[M(t,c),b],[M(b,z),d],[M(z,t),p]],
  [...right(z,t,c),...left(z,t,b),...right(c,p,b)],[
  [M(b,M(c,p)),c],[M(M(p,b),d),b],[M(M(p,b),c),b]]);
const path=[[M(a,i),b],[M(b,j),c],[M(a,c),t]];
prove("first subset",[...path,[M(e,b),a]],
  [...left(b,j,e),...left(c,e,a)],[
  [M(M(c,e),a),e],[M(e,t),a]]);
prove("second subset",[...path,[M(b,d),c]],
  [...left(a,i,d),...right(b,d,a)],[
  [M(c,M(d,a)),d],[M(M(d,a),t),a]]);
prove("intersection forces good",[...path,[M(b,d),c],[M(d,a),e],[M(e,b),a]],
  left(d,a,b),[[t,b]]);
prove("exhaustion after maximality",[...path,[M(e,t),a],[M(e,b),r],[M(r,c),b],[M(c,e),d]],
  [...left(e,b,c),...right(a,c,e)],[[M(b,d),c],[M(d,a),e]]);
