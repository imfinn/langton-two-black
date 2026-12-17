"use strict";
const assert = require("node:assert/strict");
const { record } = require("./replay.js");
const { frames, pairs } = record(20);

// Independently track a vector heading and the parity of every visited site.
let x = 0, y = 0, dx = 0, dy = 1;
const trail = [];
for (const [t,f] of frames.entries()) {
  const painted = new Set(trail.filter(k => trail.filter(p => p === k).length % 2));
  assert.deepEqual(f.sites, painted);
  assert.deepEqual([f.x,f.y],[x,y]);
  assert.ok(x >= -3 && x <= 2 && y >= -2 && y <= 1);
  assert.deepEqual([[0,1],[1,0],[0,-1],[-1,0]][f.heading],[dx+0,dy+0]);
  const key = x + "," + y;
  assert.equal(f.black, painted.has(key));
  if (t === 20) break;
  trail.push(key);
  [dx,dy] = f.black ? [-dy,dx] : [dy,-dx];
  x += dx; y += dy;
}
const dates = key => trail.flatMap((p,t) => p === key ? [t] : []);
assert.deepEqual(dates("0,-1"),[3,15]);
assert.deepEqual(dates("-2,-1"),[11,19]);
for (const {key,write,read} of pairs) {
  assert.equal(trail[write],key);
  assert.equal(trail.indexOf(key,write+1),read);
  assert.equal(frames[write].black,false);
  assert.equal(frames[read].black,true);
}
const counts = frames.slice(0,20).map(f => f.sites.size);
assert.deepEqual(counts,[0,1,2,3,4,3,4,5,6,7,6,7,8,9,10,9,8,7,6,7]);
assert.equal(counts.filter(n=>n<=6).length,11);
console.log("All 20 moves, the crossing lifetimes and the shallow-cut count passed.");
