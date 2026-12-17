/* A recording starts with call 1 at the origin, facing north on white.
   A version ends at the next read of that site, before the flip. */
const fourRanks = (() => {
  const trace = [], versions = [], black = new Map();
  const delta = [[0,1],[1,0],[0,-1],[-1,0]];
  let x = 0, y = 0, dir = 0;
  for (let t=1; t<=195; ++t) {
    const key = x+','+y, erase = black.has(key);
    trace.push({x,y,dir,erase});
    if (erase) {
      versions.push({w:black.get(key), r:t, x,y});
      black.delete(key);
    } else black.set(key,t);
    dir = (dir + (erase ? 3 : 1)) % 4;
    x += delta[dir][0];
    y += delta[dir][1];
  }
  function gap(a,b) {
    return Math.max(Math.abs(a.x-b.x), Math.abs(a.y-b.y));
  }
  function arrow(a,b,R) {
    return a.w < b.w && b.w < a.r && a.r < b.r && gap(a,b) > R;
  }
  // The reader dates already put the DAG in topological order.
  function longest(R) {
    const ending = [];
    let best = [];
    for (const b of versions) {
      let prior = [];
      for (const chain of ending) {
        if (chain.length > prior.length && arrow(chain[chain.length-1],b,R)) prior=chain;
      }
      const path = [...prior,b];
      ending.push(path);
      if (path.length > best.length) best=path;
    }
    return best;
  }
  function peak(axis) {
    let high=0;
    for (let t=0;t<=trace.length;t++) {
      const counts = new Map();
      for (const a of versions) if (a.w<=t && t<a.r) {
        const k=a[axis], count=(counts.get(k)||0)+1;
        counts.set(k,count);
        high=Math.max(high,count);
      }
    }
    return high;
  }
  return {trace,versions,arrow,gap,longest,peak};
})();
if (typeof module !== 'undefined') module.exports = fourRanks;
