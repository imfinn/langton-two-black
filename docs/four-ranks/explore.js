(() => {
  const {trace, gap, arrow, longest}=fourRanks, path=longest(2);
  const colors=['#e0fb8b','#74dfd1','#bcadff','#ffad83','#ec94c8'];
  const get=id=>document.getElementById(id);
  const surface=get('field'),ctx=surface.getContext('2d');
  const buttons=[...document.querySelectorAll('.edge')];
  let index=0;
  const label=n=>'ABCDE'[n];
  function draw(a,b) {
    const scale=surface.width/450, p=x=>225+x*44;
    ctx.setTransform(scale,0,0,scale,0,0);
    ctx.clearRect(0,0,450,450);
    for (let y=-4;y<=4;y++) for (let x=-4;x<=4;x++) {
      ctx.fillStyle='#282e49';
      ctx.fillRect(p(x)-21,p(-y)-21,42,42);
    }
    // Positions of the 195 queries. Each highlighted path starts at the first
    // writer and stops at the second reader, before that reader's departure.
    function trail(lo,hi,stroke,width) {
      ctx.beginPath();
      for (let t=lo;t<=hi;t++) {
        const pos=trace[t-1];
        ctx.lineTo(p(pos.x),p(-pos.y));
      }
      ctx.strokeStyle=stroke;ctx.lineWidth=width;
      ctx.lineJoin=ctx.lineCap='round';ctx.stroke();
    }
    trail(1,195,'#4b5373',4);
    trail(a.w,b.r,'#cabffc',3);
    for (const [k,v] of [[index,a],[index+1,b]]) {
      const x=p(v.x),y=p(-v.y);
      ctx.fillStyle=colors[k];
      ctx.beginPath();ctx.roundRect(x-19,y-19,38,38,9);ctx.fill();
      ctx.strokeStyle='#13172b';ctx.lineWidth=2;ctx.stroke();
      ctx.fillStyle='#111523';ctx.textAlign='center';ctx.textBaseline='middle';
      ctx.font='bold 21px system-ui';ctx.fillText(label(k),x,y);
    }
    surface.setAttribute('aria-label','Blank run, moves '+a.w+' through '+b.r+
      '. First site ('+a.x+', '+a.y+'), second site ('+b.x+', '+b.y+').');
  }
  function update() {
    const a=path[index], b=path[index+1], R=Number(get('distance').value);
    buttons.forEach((button,j)=>button.setAttribute('aria-pressed', String(j===index)));
    get('times').textContent=[a.w,b.w,a.r,b.r].join('  <  ');
    get('locations').textContent=label(index)+' ('+a.x+', '+a.y+')   '+label(index+1)+' ('+b.x+', '+b.y+')';
    get('dist').textContent='R = '+R;
    get('link').textContent=arrow(a,b,R) ? gap(a,b)+' > '+R+' · arrow' : gap(a,b)+' = '+R+' · no arrow';
    const len=longest(R).length-1;
    get('length').textContent=len+' arrow'+(len===1?'':'s');
    get('steps').textContent='Moves '+a.w+'–'+b.r;
    get('remark').textContent=['All distinct sites pass the distance test. The longest path grows to fourteen arrows.',
      'Sites must differ by at least two in one coordinate. There is a path one arrow longer than the five-site example.',
      'All four links survive. Every four-arrow path ends at E, so the largest disjoint collection has exactly one path.',
      'All four highlighted links disappear. Across all 78 lifetimes a single arrow is the longest path left.'][R];
    draw(a,b);
  }
  buttons.forEach((btn,i)=>btn.addEventListener('click',()=>{index=i;update();}));
  get('distance').addEventListener('input',update);
  update();
})();
