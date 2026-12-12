"use strict";

(() => {
  const $=id=>document.getElementById(id);
  const side=$("side"), time=$("time"), canvas=$("board"), heat=$("heat");
  const ctx=canvas.getContext("2d");
  const fmt=n=>n.toLocaleString("en-US");
  const directions=["E","N","W","S"];
  let model, counts, shades, t=0, frame=null, last=0;

  function stop() {
    if (frame!==null) cancelAnimationFrame(frame);
    frame=null;
    $("play").textContent="Play";
  }

  function draw(x,y) {
    const {side:N,path,seed,facing}=model;
    const u=canvas.width/(N+4), gap=Math.max(.42,u*.047);
    ctx.setTransform(1,0,0,1,0,0);
    ctx.fillStyle="#14192e";
    ctx.fillRect(0,0,canvas.width,canvas.height);
    ctx.translate(2*u,(N+2)*u);
    ctx.scale(1,-1);
    for (let j=0; j<N; j++) for (let i=0; i<N; i++) {
      const k=i+j*N;
      ctx.fillStyle=heat.checked ? shades[counts[k]] :
        (seed[k]^(counts[k]&1)) ? "#222942" : "#f7f5ff";
      ctx.fillRect(i*u+gap,j*u+gap,u-2*gap,u-2*gap);
    }
    ctx.beginPath();
    for(let i=Math.max(0,t-64); i<t; i++) {
      ctx.lineTo((path[i]%N+.5)*u,(Math.floor(path[i]/N)+.5)*u);
    }
    ctx.lineTo((x+.5)*u,(y+.5)*u);
    ctx.lineWidth=Math.max(2.5,.17*u);
    ctx.lineJoin="round";
    ctx.strokeStyle=heat.checked?"#ffaa85":"#ed682e";
    ctx.stroke();
    ctx.translate((x+.5)*u,(y+.5)*u);
    ctx.rotate(Math.PI*facing[t]/2);
    const r=Math.min(1.7*u, Math.max(.8*u,canvas.width*7/Math.max(1,canvas.clientWidth)));
    ctx.fillStyle="#dcf98c";
    ctx.strokeStyle="#0a0b17";
    ctx.lineWidth=Math.max(1.8,r*.14);
    ctx.beginPath();
    ctx.moveTo(r,0); ctx.lineTo(-r*.8,r*.85);
    ctx.lineTo(-r*.49,0); ctx.lineTo(-r*.8,-r*.85);
    ctx.closePath();
    ctx.fill();
    ctx.stroke();
  }

  function seek(target) {
    const {side:N,exit,path,facing,landing,layers,cost,link}=model;
    target=Math.min(exit,Math.max(0,Math.round(target)));
    if (target<t/2) { counts.fill(0); t=0; }
    while (t<target) counts[path[t++]]++;
    while (t>target) counts[path[--t]]--;
    const x=t===exit?landing.x:path[t]%N;
    const y=t===exit?landing.y:Math.floor(path[t]/N);
    draw(x,y);
    const strip=Math.floor(t/(cost+link));
    const phase=t===exit?"First exit":t%(cost+link)<cost?
      "Strip "+(strip+1)+" of "+layers:"Connector "+(strip+1)+" of "+(layers-1);
    const pose="("+x+", "+y+") "+directions[facing[t]];
    $("stage").textContent=phase;
    $("point").textContent=pose;
    $("now").textContent=fmt(t)+" / "+fmt(exit);
    time.value=t;
    time.setAttribute("aria-valuetext","Move "+fmt(t)+" of "+fmt(exit)+". "+phase+". "+pose);
    canvas.setAttribute("aria-label",N+" by "+N+" board. "+
      (heat.checked?"Cumulative visits.":"Current paint.")+" "+phase+". Ant at "+pose+".");
    $("reset").disabled=$("back").disabled=t===0;
    $("finish").disabled=$("next").disabled=t===exit;
    $("connector").disabled=t>=(layers-2)*(cost+link)+cost;
  }

  function mode() {
    $("key").classList.toggle("map",heat.checked);
    $("key").textContent=heat.checked?"0 to "+model.peak+" visits":"Current paint · last 64 moves";
    seek(t);
  }

  function reset() {
    stop();
    model=stackLab.stack(Number(side.value));
    const {side:N,exit,layers,cost,link}=model;
    counts=new Uint32Array(N*N);
    shades=Array.from({length:model.peak+1},(_,v)=>stackLab.heat(v,model.peak));
    t=0; time.max=exit;
    for (const key of ["layers","cost","link","exit"]) $(key).textContent=fmt(model[key]);
    $("size").textContent=N+" × "+N;
    $("example-size").textContent="Side "+N;
    $("example-time").textContent=layers+" × "+fmt(cost)+" + "+(layers-1)+" × "+link+" = "+fmt(exit);
    mode();
  }

  function tick(now) {
    const {exit,cost,link,layers}=model;
    const cycle=cost+link, i=Math.floor(t/cycle), inStrip=t%cycle<cost;
    // Show every connector, even when crossing a strip takes thousands of turns.
    const endPhase=i*cycle+(inStrip?cost:cycle);
    const rate=inStrip?layers*cost/15000:link/650;
    const moves=Math.floor(Math.min(now-last,100)*rate);
    if (moves>0) { seek(Math.min(t+moves,endPhase)); last=now; }
    if (t===exit) stop(); else frame=requestAnimationFrame(tick);
  }

  $("play").onclick=()=>{
    if (frame!==null) { stop(); return; }
    if (t===model.exit) seek(0);
    last=performance.now();
    frame=requestAnimationFrame(tick);
    $("play").textContent="Pause";
  };
  document.addEventListener("visibilitychange",()=>{ if (document.hidden) stop(); });
  time.oninput=()=>{stop(); seek(+time.value);};
  side.oninput=reset;
  heat.onchange=mode;
  const connector=()=>{
    const {cost,link}=model;
    const i=Math.floor((t+link)/(cost+link));
    return i*(cost+link)+cost;
  };
  const jump={reset:()=>0,back:()=>t-1,next:()=>t+1,connector,finish:()=>model.exit};
  for (const [id,fn] of Object.entries(jump)) $(id).onclick=()=>{ stop(); seek(fn()); };
  reset();

  // Each square in the smaller figure shows its number of departures.
  const samples={ten:stackLab.ten(), twelve:stackLab.twelve()}, level=$("level");
  let sample, plus;
  function diagonal() {
    const {side:N,exit,visits}=sample, j=Number(level.value);
    const label=(plus?"x + y":"x − y")+" = "+String(j).replace("-","−");
    const total=plus?sample.plus[j]:sample.minus[j+N-1];
    $("line").textContent=label;
    $("count").textContent=total+" visit"+(total===1?"":"s");
    level.setAttribute("aria-valuetext",label+", "+$("count").textContent);
    const grid=$("grid");
    grid.setAttribute("viewBox","0 0 "+36*N+" "+36*N);
    grid.setAttribute("aria-label",N+" by "+N+" board. Visit counts for the first "+(exit-1)+" moves. "+level.getAttribute("aria-valuetext"));
    const cells=[];
    for(let y=0;y<N;y++) for(let x=0;x<N;x++) {
      const on=(plus?x+y:x-y)===j, v=visits[x+N*y];
      const px=36*x,py=36*(N-1-y);
      const color=on?"#dcf98c":v>10?"#6447b6":v>4?"#493784":v?"#333658":"#222942";
      cells.push('<rect x="'+(px+1)+'" y="'+(py+1)+'" width="34" height="34" rx="4" fill="'+color+'"/>',
        '<text x="'+(px+18)+'" y="'+(py+23)+'" text-anchor="middle" font-family="monospace" font-size="16" fill="'+
        (on?"#111523":v?"#fcfbfe":"#adb0c8")+'">'+v+'</text>');
    }
    grid.innerHTML=cells.join("");
  }
  function choose(positive) {
    plus=positive;
    $("plus").setAttribute("aria-pressed",String(plus));
    $("minus").setAttribute("aria-pressed",String(!plus));
    const last=sample.side-1, counts=plus?sample.plus:sample.minus;
    level.min=plus?0:-last;
    level.max=plus?2*last:last;
    level.value=counts.indexOf(Math.max(...counts))+Number(level.min);
    $("range").textContent=level.min.replace("-","−")+" to "+level.max;
    diagonal();
  }
  function selectBoard(name) {
    sample=samples[name];
    for (const id of Object.keys(samples)) $(id).setAttribute("aria-pressed",String(name===id));
    choose(name==="ten");
  }
  for (const id of Object.keys(samples)) $(id).onclick=()=>selectBoard(id);
  $("plus").onclick=()=>choose(true);
  $("minus").onclick=()=>choose(false);
  level.oninput=diagonal;
  selectBoard("ten");
})();
