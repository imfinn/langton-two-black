// Run from this directory with node verify.cjs.
const assert = require('node:assert/strict');
const {run, arrows, pack} = require('./model.js');
for (const [width, expected] of [
  [4, [[5,9],[2,10],[11,15],[8,16],[6,18]]],
  [6, [[9,13],[6,14],[5,17],[2,18],[19,23],[16,24],[15,27],[12,28],[10,30]]],
]) {
  const {states, pairs} = run(width), d = width - 1;
  assert.equal(states.length - 1, 6*d);
  const exit = states.at(-1);
  assert.deepEqual([exit.x, exit.y, exit.h], [d,2,0]);
  assert.deepEqual(pairs.map(p => [p.w,p.r]), expected);
  for (const {x,y,w,r} of pairs) {
    const key = x + ',' + y;
    assert.equal(states[w-1].paint.has(key), false);
    assert.equal(states[r-1].paint.has(key), true);
    assert.ok(states.slice(w,r-1).every(p => p.x !== x || p.y !== y));
  }
  assert.equal(arrows(pairs.filter(p => p.r <= 4*d),0).length, 0);
  const edges = arrows(pairs, 0);
  assert.ok(edges.every(([,b]) => !edges.some(([c]) => b === c)));
  if (width === 6) {
    for (let r = 0; r <= 4; r++) {
      const eligible = arrows(pairs,r), chosen = pack(eligible);
      assert.equal(chosen.length, 4-r);
      assert.equal(new Set(chosen.flat()).size, 2*chosen.length);
      assert.equal(eligible.length, [12,6,3,1,0][r]);
    }
  }
  console.log(width + ' by 2 passed. ' + 6*d + ' moves, ' + pairs.length + ' completed lifetimes.');
}
