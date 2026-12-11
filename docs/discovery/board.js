/* At step n the ant has made n reads. Exclude the unread landing.
   The diagram uses a quarter-turn so that positive y points right.
   Regenerate the fallback image with node board.js > board.svg. */
(() => {
  'use strict';
  function run(k,n) {
    const black = new Set(), visits = new Map();
    const line = [[0,0]];
    const directions = [[1,0],[0,1],[-1,0],[0,-1]];
    let x = 0, y = 0, d = 0;
    for (let j = 1; j <= k; j++) black.add('0,'+(2*j));
    for (let i = 0; i < n; i++) {
      const key = x + ',' + y;
      visits.set(key, (visits.get(key)||0) + 1);
      if (black.delete(key)) d = (d + 1) % 4;
      else {black.add(key); d = (d + 3) % 4;}
      x += directions[d][0]; y += directions[d][1];
      line.push([x,y]);
    }
    return {k,n,visits,line};
  }
  function draw({k,n,visits,line}) {
    const w = 4+2*k, a = Math.min(62,612/w);
    const cx = y => 340 + (y+1.5-w/2)*a;
    const cy = x => 155 + x*a;
    let svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 680 310">' +
      '<rect width="680" height="310" fill="#14192e"/>';
    for (let x = -1; x <= 1; x++) for (let y = -1; y <= 2*k+2; y++) {
      const count = visits.get(x+','+y)||0;
      const ink = x===0 && y>0 && y<=2*k && y%2===0;
      const color = ['#252d49','#b195fa','#dcf98c'][Math.min(2,count)];
      svg += '<rect x="'+(cx(y)-.435*a)+'" y="'+(cy(x)-.435*a)+'" width="'+(.87*a)+
        '" height="'+(.87*a)+'" rx="'+(.085*a)+'" fill="'+color+'"'+
        (ink?' stroke="#ffad7d" stroke-width="3.2"':'')+'/>';
    }
    const points = line.map(([x,y])=>cx(y)+','+cy(x)).join(' ');
    svg += '<polyline points="'+points+'" fill="none" stroke="#1a1746" stroke-width="'+
      (.085*a)+'" stroke-linejoin="round"/>';
    const [hx,hy] = line[n];
    svg += '<circle cx="'+cx(0)+'" cy="'+cy(0)+'" r="'+(.15*a)+'" fill="#1a1746"/>';
    svg += '<circle cx="'+cx(hy)+'" cy="'+cy(hx)+'" r="'+(.145*a)+'" fill="white" stroke="#1a1746" stroke-width="2"/>';
    const key = 'font-family="system-ui,sans-serif" font-size="19" fill="#d5d7eb"';
    svg += '<text x="32" y="29" '+key+'>Start at (0, 0)</text><text x="648" y="29" text-anchor="end" '+key+'>North →</text>' +
      '<text x="32" y="292" '+key+'>'+visits.size+' distinct sites</text>' +
      '<text x="648" y="292" text-anchor="end" '+key+'>'+(n-visits.size)+' repeat reads</text>';
    return svg + '</svg>';
  }
  if (typeof document === 'undefined') {
    for (let k=0; k<=10; k++) {
      for (let n=0; n<=8*k+13; n++) {
        const state = run(k,n);
        const bound = Math.floor((n+7)/2) + 2*k;
        if (state.visits.size > bound || (n===8*k+13 && state.visits.size!==bound) ||
          !state.line.every(([x,y])=>Math.abs(x)<=1 && y>=-1 && y<=2*k+2)) {
          throw Error('Discovery example did not match the sharpness formula');
        }
      }
    }
    console.log(draw(run(3,37)));
    return;
  }
  const id = name => document.getElementById(name);
  const ink = id('ink'), time = id('time');
  function update() {
    const k = Number(ink.value), n = Number(time.value);
    const state = run(k,n), count = state.visits.size, bound = Math.floor((n+7)/2)+2*k;
    id('image').src = 'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(draw(state));
    id('image').alt = 'The '+k+'-mark example after '+n+' updates. The ant has read '+count+' distinct squares.';
    id('ticker').value = n+' / '+time.max;
    id('stock').value = k;
    id('value').textContent = count;
    id('bound').textContent = bound;
    id('gap').textContent = count===bound?'Equality':'Gap of '+(bound-count);
    id('prev').disabled = n===0;
    id('next').disabled = id('end').disabled = n===Number(time.max);
  }
  id('controls').hidden = false;
  ink.addEventListener('input', () => {
    time.max = 8*Number(ink.value)+13;
    time.value = time.max;
    update();
  });
  time.addEventListener('input', update);
  for (const button of document.querySelectorAll('[data-step]')) {
    button.addEventListener('click', () => {
      time.value = button.id==='end' ? time.max : Number(time.value)+Number(button.dataset.step);
      update();
    });
  }
  update();
})();
