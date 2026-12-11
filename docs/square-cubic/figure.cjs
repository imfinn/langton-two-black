// node figure.cjs > stack.svg
const {N,path,onset,visits,exit}=require('./stack.js')(46);
const p=i=>[65+(i%N)*10,515-Math.floor(i/N)*10];
let svg='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 580 554" width="580" height="554" role="img"><title>Visits to each square, from the start through first exit at step 4780. Seven five-row bands, with the highway leaving to the upper left.</title><rect width="580" height="554" fill="#14192e"/>';
svg+='<g font-size="14" font-weight="600" font-family="monospace"><text x="60" y="34" fill="#cec1ff">46 × 46</text><text x="520" y="34" text-anchor="end" fill="#dcf98c">4,780 MOVES</text></g>';
visits.forEach((v,i)=>{
  const [x,y]=p(i);
  const color=v===0?'#212743':v===1?'#715bb7':v<=3?'#a38bf3':v<=6?'#c7b8ff':v<=10?'#f0deff':'#dcf98c';
  svg+='<rect x="'+(x-4)+'" y="'+(y-4)+'" width="8" height="8" rx="1" fill="'+color+'"/>';
});
let line='M'+p(path[onset]);
for (let j=onset+1;j<exit;j++) line+='L'+p(path[j]);
svg+='<path d="'+line+'H53" fill="none" stroke="#dcf98c" stroke-width="3.6" stroke-linejoin="round"/><path d="M42 165l14-8v16z" fill="#dcf98c"/>';
for (let i of [0,onset]) {
  const [x,y]=p(path[i]);
  svg+='<circle cx="'+x+'" cy="'+y+'" r="8" stroke="#14192e" stroke-width="3" fill="'+(i?'#dcf98c':'#ffab8a')+'"/>';
}
console.log(svg+'</svg>');
