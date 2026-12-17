// A schematic of the support in B92Grid.lean. The row and column
// partners in a block are counted separately even at the same index.
(() => {
  'use strict';
  const el = id => document.getElementById(id);
  const purple = '#bea5ff', lime = '#dcf98c', coral = '#ffa77f';
  const tile = (x,y,w,h,r,fill,stroke = 'none',thickness = 1) =>
    `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${fill}" stroke="${stroke}" stroke-width="${thickness}"/>`;
  const dot = (x,y,r) => `<circle cx="${x}" cy="${y}" r="${r}" fill="${purple}"/>`;
  const diamond = (x,y,r) => `<path d="M${x} ${y-r} l${r} ${r} -${r} ${r} -${r} -${r}Z" fill="${coral}"/>`;
  const label = (x,y,text) => `<text x="${x}" y="${y}" fill="#e2e5f6" font-family="ui-monospace,Menlo,monospace" font-size="17" text-anchor="middle">${text}</text>`;
  let grid = true;
  function draw() {
    const h = +el('depth').value;
    const gap = 210 / (2*h), radius = Math.min(12, gap * .29);
    let svg = label(114,34,grid ? 'One block' : 'One row') + label(368,34,grid ? 'All blocks' : 'Lifetimes');
    // Board cells. Each outer site points up to a square and right to a diamond.
    for (let j=0; j<2*h; j++) for (let i=0; i<2*h; i++) {
      const active = grid ? i%2===0 || j%2===1 : j===h;
      svg += tile(9+i*gap,72+j*gap,gap,gap,1,active ? '#303854' : '#1c223a','#14192e');
    }
    for (let i=0; i<h; i++) {
      const x = 9 + (2*i+.5)*gap, y = 72 + (grid ? 2*(h-i)-.5 : h+.5)*gap;
      if (grid) {
        svg += `<path d="M${x} ${y-gap}v${gap}h${gap}" fill="none" stroke="#c1c7df" stroke-width="2"/>`;
        svg += tile(x-radius,y-gap-radius,2*radius,2*radius,1,lime) + diamond(x+gap,y,radius*1.23);
      }
      svg += dot(x,y,radius);
    }
    if (grid) {
      for (let i=0; i<h; i++) {
        const inset = i*7;
        svg += tile(260+inset,55+inset,214-2*inset,244-2*inset,16-2*i,'none',purple,2.6);
      }
      const dx = (190 - 14*h)/h, dy = (230 - 14*h)/h;
      for (let j=0; j<h; j++) {
        const x = 272+7*h, y = 62+7*h+j*dy;
        svg += tile(x,y+3,dx*h,dy-6,6,'#303854');
        const r = Math.min(7,dx*.18,(dy-6)*.17);
        for (let i=0; i<h; i++) {
          svg += tile(x+(i+.32)*dx-r, y+dy*.34-r,2*r,2*r,1,lime);
          svg += diamond(x+(i+.68)*dx, y+dy*.66,r*1.24);
        }
      }
    } else {
      const step = 82/(h-1);
      for (let i=0; i<h; i++) {
        const left = 265+i*step, y = 86+i*165/(h-1), right = 468-i*step;
        svg += `<path d="M${left} ${y}H${right}" stroke="${purple}" stroke-width="4"/>
          <circle cx="${left}" cy="${y}" r="7.5" fill="#14192e" stroke="${purple}" stroke-width="3"/>`;
        svg += dot(right,y,8);
      }
      svg += `<path d="M266 282H467l-8 -5m8 5-8 5" fill="none" stroke="#a6adc8" stroke-width="2"/>`;
    }
    svg += label(114,327,h+' outer sites') + label(368,327,grid ? h+' × '+(2*h)+' partners' : 'Time →');
    const count = grid ? h+2*h*h : h;
    el('level').textContent = 'h = ' + h;
    el('total').textContent = grid ? h+' + '+h+' × '+(2*h)+' = '+count : String(h);
    el('detail').textContent = grid ?
      `Each block contains ${h} column partners and ${h} row partners. The ${h} outer lifetimes enclose all ${h} blocks.` :
      `All ${h} sites lie in a single row. Each segment runs from a write of black paint (open circle) to the erasure (filled circle).`;
    el('sketch').innerHTML = svg;
    el('sketch').setAttribute('aria-label',el('detail').textContent);
    el('aligned').setAttribute('aria-pressed',String(!grid));
    el('renewal').setAttribute('aria-pressed',String(grid));
  }
  el('depth').addEventListener('input',draw);
  el('aligned').addEventListener('click',() => { grid = false; draw(); });
  el('renewal').addEventListener('click',() => { grid = true; draw(); });
  draw();
})();
