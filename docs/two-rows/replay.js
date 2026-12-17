(() => {
  'use strict';
  const el = id => document.getElementById(id);
  const full = traffic.run(6);
  const names = ['North', 'East', 'South', 'West'];
  let example = full, n = 0, timer;
  function show(t) {
    const {states, pairs, width} = example, last = states.length - 1;
    n = Math.min(last, Math.max(0, t));
    const {x, y, h, paint, completed} = states[n];
    const xPos = x => 228 + 72 * (x - (width - 1)/2);
    const yPos = y => 182 - 72 * y;
    let svg = '';
    for (let i = 0; i < width; i++) for (let j = 0; j < 2; j++) {
      const fill = paint.has(i+','+j) ? '#090b14' : '#f0f1ff';
      svg += `<rect x="${xPos(i)-35}" y="${yPos(j)-35}" width="70" height="70" rx="5" fill="${fill}" stroke="#525b7e" stroke-width="2"/>`;
    }
    const trail = states.slice(Math.max(0, n-6), n+1)
      .map(p => xPos(p.x) + ',' + yPos(p.y)).join(' ');
    svg += `<g fill="none" stroke-linejoin="round" stroke-linecap="round">
      <polyline points="${trail}" stroke="#181627" stroke-width="11"/>
      <polyline points="${trail}" stroke="#ff9468" stroke-width="6"/>
      <path d="M0 -23 L17 17 L0 10 L-17 17 Z" fill="#ff9468" stroke="#181627" stroke-width="4"
        transform="translate(${xPos(x)} ${yPos(y)}) rotate(${90*h})"/></g>`;
    el('board').innerHTML = svg;
    const desc = n === last ? 'Outside, facing north' :
      `Column ${x+1}, ${y ? 'top' : 'bottom'} row, facing ${names[h].toLowerCase()}`;
    el('board').setAttribute('aria-label', `After ${n} moves. ${desc}. ${completed} completed lifetimes.`);
    el('pose').textContent = n === last ? 'North exit' : names[h] + ' · ' + (paint.has(x+','+y) ? 'Black' : 'White');
    el('complete').textContent = completed;
    el('crossings').textContent = traffic.arrows(pairs.slice(0,completed), 0).length;
    el('time').max = last;
    el('time').value = n;
    el('move').textContent = n + ' / ' + last;
    el('back').disabled = el('reset').disabled = !n;
    el('next').disabled = el('exit').disabled = n === last;
    if (n === last) stop();
  }
  function stop() {
    clearInterval(timer); timer = null;
    el('play').textContent = n === example.states.length-1 ? 'Replay' : 'Play';
  }
  function seek(t) { show(t); stop(); }
  function select(width) {
    example = width === 6 ? full : traffic.run(4);
    el('four').setAttribute('aria-pressed', width === 4);
    el('six').setAttribute('aria-pressed', width === 6);
    seek(0);
  }
  el('play').onclick = () => {
    if (timer) { stop(); return; }
    if (n === example.states.length - 1) show(0);
    el('play').textContent = 'Pause';
    timer = setInterval(() => show(n+1), 370);
  };
  el('time').oninput = e => seek(Number(e.target.value));
  el('back').onclick = () => seek(n-1);
  el('next').onclick = () => seek(n+1);
  el('reset').onclick = () => seek(0);
  el('exit').onclick = () => seek(example.states.length-1);
  el('four').onclick = () => select(4);
  el('six').onclick = () => select(6);
  document.addEventListener('visibilitychange', () => { if (document.hidden) stop(); });
  seek(0);

  // The crossing diagram always shows all 30 calls of the width-six control.
  function chart(r) {
    const edges = traffic.arrows(full.pairs, r), packed = traffic.pack(edges);
    const colors = ['#dcf98c','#c2adff','#73e0d6','#ff9a78'];
    const X = t => 75 + t * 11.25;
    let svg = '<g font-family="ui-monospace, Menlo, monospace" font-size="17" fill="#c0c3d8">';
    for (const t of [1,5,10,15,20,25,30]) {
      svg += `<text x="${X(t)}" y="17" text-anchor="middle">${t}</text>
        <path stroke="#363e5e" stroke-width="1.2" d="M${X(t)} 30 V340"/>`;
    }
    svg += '<path d="M0 170 H460" stroke="#777f9e" stroke-dasharray="4 5"/>';
    full.pairs.forEach((p,i) => {
      const idx = packed.findIndex(pair => pair.includes(p));
      const color = colors[idx] || '#8992b2', y = 49 + 33*i + (i >= 4 ? 12 : 0);
      svg += `<text x="62" y="${y+6}" text-anchor="end">${p.w}–${p.r}</text>
        <path stroke="${color}" stroke-width="7" d="M${X(p.w)} ${y} H${X(p.r)}"/>
        <circle cx="${X(p.w)}" cy="${y}" r="6" stroke="${color}" stroke-width="3" fill="#14192e"/>
        <circle cx="${X(p.r)}" cy="${y}" r="7" fill="${color}"/>`;
      if (idx !== -1) {
        svg += `<rect x="431" y="${y-12}" width="24" height="24" rx="5" fill="${color}"/>
          <text x="443" y="${y+6}" font-weight="bold" fill="#14192e" text-anchor="middle">${'ABCD'[idx]}</text>`;
      }
    });
    el('plot').innerHTML = svg + '</g>';
    el('all').textContent = edges.length;
    el('disjoint').textContent = packed.length;
    el('distance').textContent = r;
    const reading = packed.map(([a,b],i) => `${'ABCD'[i]} joins calls ${a.w}–${a.r} to ${b.w}–${b.r}.`).join(' ');
    el('plot').setAttribute('aria-label','Nine lifetimes. ' + (reading || 'No crossings at this threshold.'));
    el('summary').textContent = edges.length === 0 ? 'No sites with crossing lifetimes are far enough apart.' :
      `${edges.length} possible ${edges.length === 1 ? 'arrow' : 'arrows'} at distance greater than ${r}. At most ${packed.length} ${packed.length === 1 ? 'fits' : 'fit'} without reuse.`;
  }
  el('radius').oninput = e => chart(Number(e.target.value));
  chart(0);
})();
