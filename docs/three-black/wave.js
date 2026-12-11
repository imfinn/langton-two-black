/* Data from Langton/MarkersWord.lean (least significant bit first).
   Run node wave.js > wave.svg to audit the small census and regenerate
   the initial view. The interactive demo is independent of Lean. */
(() => {
  'use strict';
  const W = '11010000101111000010010000111101000010000111101000010110011110011000011001011011010110000110110000110000';
  const packed = '0x5b34f2685e10bc2cbd61a1ecd986619af78554f24f21ebc2a4af535bc266b0de10a685861bd0f5642ca5e17856186cc335e1661986685e10bc2bd9e6190ad0af661986685e10bc2b0d543d86a87b49a17842f0942f095e130cbc243dea17842f0a6193cf2161b7856f095e10bd861a87a17842cd0f4f3ca13cf27961b7bc2f0bc26f5ec9a10f7ada9e43d2795e90926f084f3c84d3c9e795e13ca1ef6d3c9087b326961a59618687a1e85861acbd61a1ecd35e10bc2b2161a619e685e130cbc243dea17842f0a6193cf2161aa1ecbc243dea17842f0a6193cf2161aa1ebc2797bc210f5861b42f0ac858698679a1784c32f090f7a85e10bc29864f3c8586a87a543d0ade121784279e424285e10bc2def0bdb279e485861bd7bc243dea17842f0a6193cf2161aa1ebc2797bc210f5861b42f0ac858698679a1784c32f090f7a85e10bc29864f3c8586a87a6f0843d618685e10bc2b2161aa';
  const wave = BigInt(packed).toString(2).padStart(2752,'0').split('').reverse().join('');
  const markers = '01010 010011 101001 110111 111011 0100101 1001001 1001101 1010111 1100100 1110010 1110101 00110011 00110101 01011010 01100110 10010111 10011001 10101101 10110010 10110100 10111101 11011001 11011011 11100111 000101101 001000010 001011000 001101101 100101100 101000011 101011001 101101100 110000101 0100001001 1100001000'.split(' ');
  const cyclic = W+W;
  const sample = i => (wave+wave).slice(i,i+10);
  const defect = i => !cyclic.includes(sample(i));
  const fmt = n => n.toLocaleString('en-US');
  const directions = [[1,0],[0,1],[-1,0],[0,-1]];
  let x = -13, y = -50, d = 2;
  const route = [[x,y]];
  for (const bit of wave) {
    d=(d+(bit==='1'?1:3))%4;
    x+=directions[d][0];y+=directions[d][1];
    route.push([x,y]);
  }

  function draw() {
    const xy = ([rx,ry]) => (356+8*rx)+','+(-193-8*ry);
    const path = route.map(xy).join(' ');
    const colors = ['#7364c9','#9582ef','#b49bff','#d0bbff'];
    let svg='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 580 476">' +
      '<defs><pattern id="g" width="40" height="40" patternUnits="userSpaceOnUse" x="36" y="7">' +
      '<path d="M0 40V0H40" fill="none" stroke="#2b3353" stroke-width="1.4"/></pattern></defs>' +
      '<rect width="580" height="476" fill="#14192e"/><rect width="580" height="476" fill="url(#g)"/>' +
      '<polyline points="'+path+'" fill="none" stroke="#1c1539" stroke-linejoin="round" stroke-width="6"/>';
    colors.forEach((color,i) => {
      svg+='<polyline points="'+route.slice(i*688,(i+1)*688+1).map(xy).join(' ')+
        '" fill="none" stroke="'+color+'" stroke-width="3.2" stroke-linejoin="round"/>';
    });
    svg+='<g fill="none" stroke="#dcf98c" stroke-width="1.7">'+
      '<path d="M252 207H393M92 367H393" stroke-dasharray="4 4"/>'+
      '<circle cx="252" cy="207" r="6.8" fill="#14192e" stroke-width="3"/>'+
      '<circle cx="92" cy="367" r="7" fill="#dcf98c"/></g>' +
      '<g fill="#dcf98c" font-family="system-ui,sans-serif" font-size="19" font-weight="600">' +
      '<text x="404" y="204">Start</text><text x="404" y="364">After 2,752</text></g>'+
      '<g fill="#ede9ff" font-family="monospace" font-size="18">'+
      '<text x="404" y="231">(−13, −50)</text><text x="404" y="391">(−33, −70)</text></g>';
    return svg+'</svg>';
  }

  if (typeof document==='undefined') {
    const bad = [];
    for (let i=0; i<wave.length; i++) {
      if (defect(i)) bad.push(sample(i));
      if (defect(i)!==markers.some(m=>sample(i).includes(m))) throw Error('Marker mismatch');
    }
    if (wave.length!==2752 || d!==2 || x!==-33 || y!==-70 || bad.length!==1324 ||
        new Set(bad).size!==302 || new Set(markers).size!==36 || !markers.every(m=>wave.includes(m))) {
      throw Error('Unexpected word or endpoint');
    }
    console.log(draw());
    return;
  }
  const id = name => document.getElementById(name);
  const knob = id('parameter');
  function timeline() {
    const j = Number(knob.value);
    const a = 167037+4160*j, len=22603+2752*j, T=229376+6912*j;
    const point = (x,y)=>'('+(x-20*j)+', '+(y-20*j)+')';
    id('j').value = j;
    id('tri').textContent = [point(-399,-372),point(-600,-579),point(-200,-217)].join('  ·  ');
    id('onset').textContent = fmt(a);
    id('length').textContent = fmt(len);
    id('cutoff').textContent = fmt(T);
    id('blocks').textContent = fmt(8+j);
    id('bad').textContent = fmt(1324*(j+8));
    id('before').style.flex = a;
    id('during').style.flex = len;
    id('after').style.flex = T-a-len;
  }

  const slider=id('offset');
  function explain() {
    const i = Number(slider.value), word = sample(i);
    const marker = markers.find(m=>word.includes(m));
    const pos = marker ? word.indexOf(marker) : -1;
    const row=id('turns');
    row.textContent='';
    for(let j=0;j<10;j++) {
      const t=document.createElement('span');
      t.textContent=word[j]==='1'?'L':'R';
      if (marker && j>=pos && j<pos+marker.length) t.className='marker';
      row.append(t);
    }
    id('start').value = fmt(i);
    id('result').textContent=marker?'Defect':'Standard';
    id('why').textContent=marker?
      'The highlighted turns form the marker '+marker+'. No phase of the standard highway contains this ten-turn window.':
      'This ten-turn sequence matches the highway starting at phase '+cyclic.indexOf(word)+' of the Lean reference word.';
  }
  for(const button of document.querySelectorAll('[data-defect]')) {
    button.addEventListener('click', () => {
      let i = Number(slider.value);
      do i=(i+1)%wave.length; while(defect(i)!==(button.dataset.defect==='yes'));
      slider.value=i;
      explain();
    });
  }
  id('param-controls').hidden=false;
  id('window-controls').hidden=false;
  knob.addEventListener('input',timeline);
  slider.addEventListener('input',explain);
  timeline();
  explain();
})();
