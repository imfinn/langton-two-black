// The two finite controls in Langton/F63Control.lean, with 1-based endpoints.
const traffic = (() => {
  function run(width) {
    const d = width - 1;
    const paint = new Set(['0,1']);
    for (let i = 1; i < d; i++) paint.add(i + ',0');
    const pending = new Map(), pairs = [], states = [];
    let x = 0, y = 1, h = 2; // north, east, south, west
    for (let t = 0; t <= 6 * d; t++) {
      const key = x + ',' + y, black = paint.has(key);
      states.push({x, y, h, paint: new Set(paint), completed: pairs.length});
      if (x < 0 || width <= x || y < 0 || 1 < y) return {width, states, pairs};
      if (black) {
        if (pending.has(key)) {
          pairs.push({x, y, w: pending.get(key), r: t + 1});
          pending.delete(key);
        }
        paint.delete(key);
      } else {
        paint.add(key);
        pending.set(key, t + 1);
      }
      h = (h + (black ? 3 : 1)) % 4;
      x += [0, 1, 0, -1][h];
      y += [1, 0, -1, 0][h];
    }
    throw new Error('Expected the ant to exit.');
  }

  function arrows(pairs, radius) {
    const edges = [];
    for (const a of pairs) for (const b of pairs) {
      if (a.w < b.w && b.w < a.r && a.r < b.r &&
        Math.max(Math.abs(a.x - b.x), Math.abs(a.y - b.y)) > radius) {
        edges.push([a, b]);
      }
    }
    return edges;
  }

  // Enumerate disjoint sets of arrows. The larger example has just 12 arrows.
  function pack(edges) {
    let best = [];
    const used = new Set(), picked = [];
    function search(start) {
      if (picked.length > best.length) best = picked.slice();
      for (let i = start; i < edges.length; i++) {
        const [a, b] = edges[i];
        if (used.has(a) || used.has(b)) continue;
        used.add(a); used.add(b); picked.push(edges[i]);
        search(i + 1);
        used.delete(a); used.delete(b); picked.pop();
      }
    }
    search(0);
    return best;
  }
  return {run, arrows, pack};
})();
if (typeof module !== 'undefined') module.exports = traffic;
