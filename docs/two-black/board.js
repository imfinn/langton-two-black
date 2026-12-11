/* Ordinary ant, white → right, black → left, then flip and advance.
   The diagram is a replay of the pair in MarkersRecords.lean.
   Regenerate the fallback image with node board.js > board.svg. */
(() => {
  'use strict';
  const seed = [[-36,-11],[-2,-58]];
  const stride = 4096;
  const code = (x,y) => y * stride + x;
  const decode = z => [z - Math.round(z / stride) * stride, Math.round(z / stride)];
  const moves = [1, stride, -1, -stride];
  const cells = new Set(seed.map(([x,y]) => code(x,y)));
  const poses = [0];
  const dirs = [1];
  let now = 0;
  function flip(z) {
    if (!cells.delete(z)) cells.add(z);
  }
  function seek(t) {
    while (now > t) flip(poses[--now]);
    while (now < t) {
      const z = poses[now];
      const d = (dirs[now] + (cells.has(z) ? 1 : 3)) % 4;
      flip(z);
      now++;
      dirs[now] = d;
      poses[now] = z + moves[d];
    }
  }
  function draw() {
    const [x,y] = decode(poses[now]);
    let left = -43, right = 7, bottom = -65, top = 7;
    let dark = '';
    for (const z of cells) {
      const [i,j] = decode(z);
      left = Math.min(i,left); right = Math.max(i,right);
      top = Math.max(j,top); bottom = Math.min(j,bottom);
      dark += 'M' + i + ' ' + (-j) + 'h1v1h-1Z';
    }
    const scale = Math.min(610 / (right-left), 331 / (top-bottom));
    const midX = (left+right+1)/2, midY = (-top-bottom+1)/2;
    const sx = x => 340 + (x+.5-midX)*scale, sy = y => 195 - (y-.5+midY)*scale;
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 680 390">' +
      '<rect width="680" height="390" fill="#14192e"/>' +
      '<path stroke="#2b3353" fill="none" d="M0 '+sy(0)+'H680M'+sx(0)+' 0V390"/>' +
      '<g transform="translate('+(340-midX*scale)+' '+(195-midY*scale)+') scale('+scale+')">' +
      '<path fill="#b195fa" d="'+dark+'"/></g>' +
      seed.map(([i,j]) => '<rect fill="none" stroke="#ffad7d" stroke-width="2.4" x="'+(sx(i)-6.5)+'" y="'+(sy(j)-6.5)+'" width="13" height="13" rx="2"/>').join('') +
      '<circle cx="'+sx(x)+'" cy="'+sy(y)+'" r="5.6" stroke="#111523" stroke-width="1.5" fill="#dcf98c"/></svg>';
  }
  const end = 280104;
  seek(end);
  const caption = () => {
    const [x,y] = decode(poses[now]);
    return '(' + x + ', ' + y + ') · ' + ['east','north','west','south'][dirs[now]];
  };
  if (typeof document === 'undefined') {
    if (poses.indexOf(code(...seed[0])) !== 10951 || poses.indexOf(code(...seed[1])) !== 67756 ||
        poses[end] - poses[280000] !== code(2,-2) || dirs[end] !== dirs[280000]) {
      throw Error('Example failed its coordinate check');
    }
    const W = '11010000101111000010010000111101000010000111101000010110011110011000011001011011010110000110110000110000';
    const cyclic = W+W;
    const reads = dirs.slice(1).map((d,i)=>(d-dirs[i]+4)%4===1?'1':'0').join('');
    let defects=0;
    for (let i=0; i<280000; i++) if (!cyclic.includes(reads.slice(i,i+10))) defects++;
    if (defects!==146154 || reads.slice(280000)!==cyclic.slice(11,115)) {
      throw Error('Example failed its word check');
    }
    console.log(draw());
    return;
  }
  const id = name => document.getElementById(name);
  const range = id('time');
  function show() {
    seek(Number(range.value));
    id('image').src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(draw());
    id('image').alt = 'Replayed board after ' + now + ' updates. The ant is at ' + caption() + '.';
    id('pose').textContent = caption();
    id('ticker').value = now.toLocaleString('en-US');
  }
  id('controls').hidden = false;
  range.addEventListener('input', show);
  for (const button of document.querySelectorAll('[data-time]')) {
    button.addEventListener('click', () => {range.value = button.dataset.time; show();});
  }
  show();
})();
