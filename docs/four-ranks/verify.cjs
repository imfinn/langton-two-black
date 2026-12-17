const assert = require('node:assert/strict');
const {trace,versions,longest,arrow,peak} = require('./trace.js');
assert.equal(trace.length,195);
assert.equal(versions.length,78);
assert.deepEqual([peak('x'),peak('y')],[5,4]);
const path = longest(2);
assert.deepEqual(path.map(a=>[a.w,a.r,a.x,a.y]),[
  [3,51,1,-1],[13,125,-2,0],[43,147,1,-3],[57,169,2,0],[135,195,-1,-1]
]);
// Reconstruct every pair from visits at each site independently of the mask.
const sites = new Map();
trace.forEach(({x,y,erase},i)=>{
  const key=[x,y].join(',');
  const visits=sites.get(key)||[];
  assert.equal(erase, visits.length%2 === 1);
  visits.push(i+1);
  sites.set(key,visits);
});
const pairs=[];
for (const [key,dates] of sites) {
  const [x,y]=key.split(',').map(Number);
  for(let i=1;i<dates.length;i+=2) pairs.push({w:dates[i-1],r:dates[i],x,y});
}
assert.deepEqual(pairs.sort((a,b)=>a.r-b.r),versions);
for (const [R,n] of [14,5,4,1].entries()) {
  assert.equal(longest(R).length-1,n);
  console.log('R =',R,'   Longest path in arrows:',n);
}
// Every complete 4-arrow path at R=2 uses the same final pair.
// This proves the packing maximum equals one for this particular example.
let ends = versions;
for (let i=0; i<4; i++) ends=versions.filter(b=>ends.some(a=>arrow(a,b,2)));
assert.deepEqual(ends,[path[4]]);
console.log('195 calls, 78 pairs, 39 holes. At R = 2, packing number 1 and line cap 5.');
