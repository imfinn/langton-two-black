// Compute actual next visits. Call zero starts at the origin, facing north.
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const paint = new Map(), trace = [], versions = new Map();
  let x = 0, y = 0, dir = 0;
  for (let t = 0; t < 64; t++) {
    trace.push([x,y]);
    const key = x + ',' + y, black = paint.has(key);
    if (black) {
      const w = paint.get(key);
      versions.set(w, {w, r:t, x, y});
      paint.delete(key);
    } else {
      paint.set(key, t);
    }
    dir = (dir + (black ? 3 : 1)) % 4;
    x += [0,1,0,-1][dir];
    y += [1,0,-1,0][dir];
  }
  const selected = [2,7,55,11].map(t => versions.get(t));
  const [a,b,c,d] = selected;
  const colors = ['#bea5ff','#dcf98c','#76e0d4','#ffa77f'];
  const site = (x,y) => [30 + (x+3)*40, 43 + (1-y)*40];
  let board = '<rect x="10" y="23" width="240" height="240" rx="6" fill="#272d47"/>';
  for (let t = 1; t < 6; t++) {
    board += `<path stroke="#4b5067" d="M${10+t*40} 23v240M10 ${23+t*40}h240"/>`;
  }
  board += `<polyline points="${trace.map(p => site(...p).join(',')).join(' ')}" fill="none" stroke="#747b9c" stroke-width="4" stroke-linejoin="round"/>`;
  selected.forEach((p,i) => {
    const [u,v] = site(p.x,p.y), y = 43 + 65*i, name = 'ABCJ'[i];
    board += `<g fill="${colors[i]}">
      <circle cx="${u}" cy="${v}" r="16"/>
      <text x="${u}" y="${v+7}" font-size="19" font-weight="bold" fill="#111523" text-anchor="middle">${name}</text>
      <text x="280" y="${y}" font-size="21" font-weight="bold">${name}  ${p.w} → ${p.r}</text>
      <text x="280" y="${y+24}" font-size="18" fill="#c8cce0">(${p.x}, ${p.y})</text></g>`;
  });
  byId('board').innerHTML = '<g font-family="ui-monospace,Menlo,monospace">'+board+'</g>';
  byId('board').setAttribute('aria-label',selected.map((p,i) =>
    `${'ABCJ'[i]} at (${p.x}, ${p.y}), calls ${p.w} to ${p.r}`).join('. '));
  const dist = (p,q) => Math.max(Math.abs(p.x-q.x),Math.abs(p.y-q.y));
  const arrow = (p,q,r) => p.w < q.w && q.w < p.r && p.r < q.r && dist(p,q) > r;
  const nest = (p,q,d,l) => (p.x === q.x || p.y === q.y) && dist(p,q) > d &&
    p.w + l <= q.w && q.w + l <= q.r && q.r + l <= p.r;
  function update() {
    const distance = +byId('distance').value, margin = +byId('margin').value;
    // On these four versions only A → B → C and A around J can qualify.
    const path = arrow(a,b,distance) && arrow(b,c,distance);
    const pair = nest(a,d,distance,margin);
    byId('gap').textContent = 'R = D = ' + distance;
    byId('lag').textContent = 'L = ' + margin;
    byId('holes').textContent = trace.length - 2*selected.length;
    byId('paths').textContent = Number(path);
    byId('nests').textContent = Number(pair);
    const explain = [path ? 'Both arrow distances are 2, above the threshold.' :
      'Neither arrow clears the distance threshold. Each spans 2 squares.'];
    if (pair) explain.push('A encloses J with distance 3 and a shortest time gap of 8.');
    if (distance >= 3) explain.push('The pair also needs a distance threshold below 3.');
    if (margin > 8) explain.push('J lasts only 8 calls, below the time margin.');
    byId('reason').textContent = explain.join(' ');
  }
  ['distance','margin'].forEach(id => byId(id).addEventListener('input',update));
  update();
})();
