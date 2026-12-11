"use strict";
(() => {
  const get = id => document.getElementById(id);
  const side=get('side'), time=get('time'), canvas=get('board'), ctx=canvas.getContext('2d');
  const play=get('play'), fmt=v=>v.toLocaleString('en-US');
  let model, board, t=0, frame=null, last=0;
  function stop() {
    if (frame!==null) cancelAnimationFrame(frame);
    play.textContent='Play'; frame=null;
  }
  function seek(target) {
    const {N,seed,path,facing,exit,onset,cost,k,layers,w}=model;
    target=Math.max(0,Math.min(exit,Math.round(target)));
    if (target<t/2) { board.set(seed); t=0; }
    while (t<target) board[path[t++]]^=1;
    while (t>target) board[path[--t]]^=1;
    const x=t===exit?-1:path[t]%N, y=t===exit?10*k+5:Math.floor(path[t]/N);
    const u=canvas.width/(N+4),gap=Math.max(.5,u*.047);
    ctx.setTransform(1,0,0,1,0,0);
    ctx.fillStyle='#14192e';ctx.fillRect(0,0,canvas.width,canvas.height);
    ctx.translate(2*u,(N+2)*u);ctx.scale(1,-1);
    for (let j=0;j<N;j++) for (let i=0;i<N;i++) {
      const inBand=i>=8 && i<8+w && j<layers*5;
      ctx.fillStyle=board[i+N*j]?'#181c34':inBand?(Math.floor(j/5)%2?'#d0c2fa':'#eee8ff'):'#fdfaff';
      ctx.fillRect(i*u+gap,j*u+gap,u-2*gap,u-2*gap);
    }
    ctx.beginPath();
    const start=Math.max(0,t-72);
    for(let i=start;i<t;i++) ctx.lineTo((path[i]%N+.5)*u,(Math.floor(path[i]/N)+.5)*u);
    ctx.lineTo((x+.5)*u,(y+.5)*u);
    ctx.lineWidth=Math.max(2,.16*u);ctx.lineJoin='round';ctx.strokeStyle='#ec6e42';ctx.stroke();
    ctx.translate((x+.5)*u,(y+.5)*u); ctx.rotate(Math.PI*facing[t]/2);
    const r=Math.max(.62*u,8);
    ctx.fillStyle='#dcf98c';ctx.strokeStyle='#101528';ctx.lineWidth=Math.max(1.5,r*.16);
    ctx.beginPath();ctx.moveTo(r,0);ctx.lineTo(-r*.72,r*.78);ctx.lineTo(-r*.72,-r*.78);
    ctx.closePath();ctx.fill();ctx.stroke();
    let i=0,s=0,phase='';
    for (;i<layers;i++) {
      if (t<s+cost) {phase='Layer '+(i+1)+' of '+layers; break;}
      s+=cost;
      if(i===layers-1) break;
      s+=i%2?14:6;
      if (t<s) { phase=i%2?'East connector':'West connector'; break; }
    }
    if(t>=onset) phase=t===exit?'First exit':t===onset?'First permanent turn':'Highway · +'+(t-onset);
    time.value=t;
    get('now').textContent=fmt(t)+' / '+fmt(exit);
    get('stage').textContent=phase;
    get('point').textContent='('+x+', '+y+') '+['E','N','W','S'][facing[t]];
  }
  function reset() {
    stop(); model=squareStack(+side.value);board=model.seed.slice();t=0;time.max=model.exit;
    for(const key of ['layers','onset','exit','cost']) get(key).textContent=fmt(model[key]);
    get('size').textContent=model.N+' × '+model.N; seek(0);
  }
  function tick(now) {
    const n= Math.floor(Math.min(now-last,80)*(t>=model.onset ? .023 : model.onset/18000));
    if (n>0) {
      seek(t<model.onset?Math.min(t+n,model.onset):t+n);
      last=now;
    }
    if(t===model.exit) stop(); else frame=requestAnimationFrame(tick);
  }
  play.onclick=()=>{
    if (frame!==null) {stop(); return;}
    if (t===model.exit) seek(0);
    last=performance.now(); frame=requestAnimationFrame(tick);play.textContent='Pause';
  };
  document.addEventListener('visibilitychange',()=>{if(document.hidden) stop();});
  time.oninput=()=>{stop();seek(+time.value);};
  side.oninput=reset;
  for(const [id,fn] of Object.entries({start:()=>0,back:()=>t-1,next:()=>t+1,
    launch:()=>model.onset,finish:()=>model.exit})) get(id).onclick=()=>{stop();seek(fn());};
  reset();
})();
