// Archon: Island Conquest v2. Authoritative multiplayer server (Node 18+, ws). Deploy on Render.
const http=require('http'),fs=require('fs'),path=require('path'),{WebSocketServer}=require('ws');
const W=150,H=100,N=W*H,WIN=.4,R=Math.random,J=JSON.stringify;
// terrain 0 water 1 grass 2 forest 3 mountain 4 desert 5 beach
const BASE=[0,.5,.4,.6,.2,.3],DEF=[0,1,1.4,1.8,1,1],CLAIM=[0,1,1,2,1,1];
// buildings id:[cost,gold/s] 1 village 2 barracks 3 fortress 4 farm 5 market 6 mine 7 watchtower 8 castle 9 port 10 academy; 11 = neutral ruin
const BD={1:[60,3],2:[90,0],3:[120,0],4:[40,1.5],5:[140,4],6:[80,5],7:[50,0],8:[250,1],9:[90,2],10:[150,0]},BDEF={3:1.6,8:2.4},VIS={7:5,8:3};
const slots=[0,1,2,3].map(id=>({id,name:'Bot '+(id+1),k:id,ws:null,gold:0,inc:0,tiles:1,units:0,ac:0,dead:false,ev:[]}));
let G;
const nb=i=>{const x=i%W,r=[];if(x>0)r.push(i-1);if(x<W-1)r.push(i+1);if(i>=W)r.push(i-W);if(i<N-W)r.push(i+W);return r};
function rng(s){return()=>{s|=0;s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function noise(r,sc){const gw=Math.ceil(W/sc)+2,gh=Math.ceil(H/sc)+2,g=Array.from({length:gw*gh},()=>r()),s=t=>t*t*(3-2*t);
  return(x,y)=>{const a=x/sc,b=y/sc,i=a|0,j=b|0,u=s(a-i),v=s(b-j),q=(p,k)=>g[k*gw+p],
    t=q(i,j)+(q(i+1,j)-q(i,j))*u,m=q(i,j+1)+(q(i+1,j+1)-q(i,j+1))*u;return t+(m-t)*v}}
function genMap(seed){const K=W/96,r=rng(seed),a=noise(r,18*K),b=noise(r,7*K),m=noise(r,12*K),k=noise(r,9*K),j=noise(r,3),l=noise(r,10*K),map=new Array(N);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const d=Math.hypot((x-W/2)/(W/2),(y-H/2)/(H/2)),e=.6*a(x,y)+.4*b(x,y)+(j(x,y)-.5)*.16+.3-d*.62,q=m(x,y);
    map[y*W+x]=e<.3||(l(x,y)>.8&&e>.45)?0:e<.34?5:(k(x,y)>.64&&e>.42)?3:q<.3?4:q>.6?2:1}
  return map}
function spawn(map,id){const an=Math.PI/4+id*Math.PI/2,cx=W/2+Math.cos(an)*W*.3,cy=H/2+Math.sin(an)*H*.3;let best=0,bd=1e9;
  for(let i=0;i<N;i++){if(map[i]!==1&&map[i]!==2)continue;const d=(i%W-cx)**2+((i/W|0)-cy)**2;if(d<bd){bd=d;best=i}}
  return best}
const init=p=>({t:'init',me:p.id,w:W,h:H,map:G.map});
function reset(){const map=genMap(R()*1e9|0);
  G={t:0,over:0,win:'',map,own:new Array(N).fill(-1),gar:new Array(N).fill(0),b:new Array(N).fill(0),land:map.filter(v=>v).length};
  for(const p of slots){p.gold=120;p.inc=0;p.tiles=1;p.dead=false;p.ev=[];if(!p.ws)p.k=R()*4|0;const i=spawn(map,p.id);G.own[i]=p.id;G.gar[i]=5;G.b[i]=8;if(p.ws&&p.ws.readyState===1)p.ws.send(J(init(p)))}
  for(let n=0;n<70;n++){const i=R()*N|0;if(map[i]&&G.own[i]<0&&!G.b[i])G.b[i]=11}}
function take(p,j){const {own,gar,b,map}=G,say=s=>p.ev.push(s);if(j<0||j>=N||!map[j]||own[j]===p.id)return;
  const src=nb(j).filter(s=>own[s]===p.id);
  if(!src.length&&nb(j).some(s=>!map[s])){const x=j%W,y=j/W|0;for(let i=0;i<N;i++)if(own[i]===p.id&&b[i]===9&&Math.abs(i%W-x)<=9&&Math.abs((i/W|0)-y)<=9)src.push(i)}
  if(!src.length)return say('Pick land next to your territory, or a coast within 9 tiles of your Port');
  if(own[j]<0){const c=p.k===2&&map[j]===3?1:CLAIM[map[j]],s=src.reduce((a,x)=>gar[x]>gar[a]?x:a),need=Math.max(0,c+1-gar[s]),cost=need*rcost(p);
    if(p.gold<cost)return say('Need '+Math.ceil(cost)+' gold for the units');
    p.gold-=cost;gar[s]+=need-c;own[j]=p.id;gar[j]=c+(p.k===3?1:0);
    if(b[j]===11){const g=80+R()*120|0;p.gold+=g;b[j]=0;say('Ancient ruins: +'+g+' gold')}return}
  let n=0;for(const s of src){const u=Math.max(0,gar[s]-1);n+=u;gar[s]-=u}
  if(!n)return say('No spare units next to that tile. Recruit beside it first');
  say(fight(p,j,n,Math.min(3,src.length-1))?'Captured!':'Attack repelled')}
// defence = garrison x terrain x building x kingdom x cohesion (+6% per friendly neighbour of the defender)
const defOf=j=>{const{gar,map,b,own}=G,q=slots[own[j]];return(gar[j]+.5)*DEF[map[j]]*(BDEF[b[j]]||1)*(q.k===2?1.25:1)*(1+.06*nb(j).filter(s=>own[s]===own[j]).length)};
// attack = units x kingdom x flanking (+12% per extra side attacking). Winner plunders half the building cost.
function fight(p,j,n,fl){const{own,gar,b}=G,q=slots[own[j]],a=n*(.9+R()*.2)*(p.k===1?1.15:1)*(1+.12*fl),d=defOf(j);
  if(a>d){const bb=b[j];q.ev.push('Lost a tile to '+p.name);own[j]=p.id;gar[j]=Math.max(1,Math.round(n*(1-d/a)));
    if(BD[bb]){const g=BD[bb][0]>>1;p.gold+=g;p.ev.push('Plundered '+g+' gold');if(bb!==8&&R()<.4)b[j]=0}return 1}
  gar[j]=Math.max(0,Math.round(gar[j]*(1-a/d)));return 0}
const ok=(i,t)=>{const m=G.map[i];return t===4?m===1:t===6?m===3||m===4:t===9?nb(i).some(j=>!G.map[j]):true};
const rcost=p=>20-Math.min(9,p.ac*3)-(p.k===1?4:0);
// m.t: build{i,b} | recruit{i} | go{i,j} = claim neutral / attack enemy / reinforce own
function act(p,m){if(G.over||p.dead)return;if(m.t==='take')return take(p,m.j|0);const i=m.i|0,j=m.j|0,{own,gar,b,map}=G;if(i<0||i>=N||own[i]!==p.id)return;
  if(m.t==='build'){const c=BD[m.b];if(c&&!b[i]&&p.gold>=c[0]&&ok(i,m.b)){p.gold-=c[0];b[i]=m.b}}
  else if(m.t==='recruit'){const big=b[i]===2||b[i]===8,c=rcost(p)*(big?2:1);if(p.gold<c)p.ev.push('Need '+c+' gold');else if(gar[i]<75){p.gold-=c;gar[i]+=big?3:1}}
  else if(m.t==='go'&&j>=0&&j<N&&nb(i).includes(j)&&map[j]&&gar[i]>1){
    if(own[j]===p.id){gar[j]=Math.min(79,gar[j]+gar[i]-1);gar[i]=1}
    else if(own[j]<0){const c=p.k===2&&map[j]===3?1:CLAIM[map[j]];
      if(gar[i]>c){gar[i]-=c;own[j]=p.id;gar[j]=c+(p.k===3?1:0);
        if(b[j]===11){const g=80+R()*120|0;p.gold+=g;b[j]=0;p.ev.push('Ancient ruins: +'+g+' gold')}}}
    else{const n=gar[i]-1;gar[i]=1;fight(p,j,n,0)}}}
function bot(p){const mine=[];for(let i=0;i<N;i++)if(G.own[i]===p.id)mine.push(i);const pick=()=>mine[R()*mine.length|0];
  if(p.gold>=50&&R()<.4)act(p,{t:'build',i:pick(),b:[1,1,4,4,2,2,5,6,7,3,9,10,8][R()*13|0]});
  for(const i of mine)if((G.b[i]===2||G.b[i]===8)&&p.gold>=40&&G.gar[i]<8)act(p,{t:'recruit',i});
  for(let k=0;k<6;k++){const i=pick(),o=nb(i).filter(j=>G.map[j]&&G.own[j]!==p.id&&(G.own[j]<0||(G.gar[i]>1&&G.gar[j]*2<G.gar[i]))),f=nb(i).filter(j=>G.own[j]===p.id);
    if(o.length){const j=o[R()*o.length|0];if(G.own[j]<0)take(p,j);else act(p,{t:'go',i,j})}else if(f.length&&G.gar[i]>1)act(p,{t:'go',i,j:f[R()*f.length|0]})}}
function tick(){if(G.over){if(--G.over<1)reset();return}G.t++;
  const inc=[0,0,0,0],un=[0,0,0,0],cnt=[0,0,0,0],ac=[0,0,0,0];
  for(let i=0;i<N;i++){const o=G.own[i];if(o<0)continue;const b=G.b[i];cnt[o]++;un[o]+=G.gar[i];inc[o]+=BASE[G.map[i]]+(BD[b]?BD[b][1]:0)+(b===1?nb(i).filter(j=>G.b[j]===4&&G.own[j]===o).length:0);if(b===10)ac[o]++;if((b===2||b===8)&&G.t%5===0&&G.gar[i]<40)G.gar[i]++}
  for(const p of slots){p.tiles=cnt[p.id];p.units=un[p.id];p.ac=ac[p.id];p.inc=inc[p.id]*(p.k===0?1.25:1)-un[p.id]*.15;p.dead=!cnt[p.id];
    if(p.dead)continue;p.gold=Math.max(0,p.gold+p.inc);if(!p.ws){if(G.t%2===0)bot(p);p.ev.length=0}}
  const alive=slots.filter(p=>!p.dead),w=slots.find(p=>p.tiles>=G.land*WIN)||(alive.length===1&&alive[0]);
  if(w){G.win=w.name;G.over=15}}
function view(p){const vis=new Uint8Array(N);
  for(let i=0;i<N;i++)if(G.own[i]===p.id){const r=VIS[G.b[i]]||2,x0=i%W,y0=i/W|0;
    for(let y=-r;y<=r;y++)for(let x=-r;x<=r;x++){const X=x0+x,Y=y0+y;if(X>=0&&X<W&&Y>=0&&Y<H&&Math.abs(x)+Math.abs(y)<=r)vis[Y*W+X]=1}}
  let o='',b='',g='';
  for(let i=0;i<N;i++){if(vis[i]){o+=G.own[i]<0?'.':String.fromCharCode(48+G.own[i]);b+=String.fromCharCode(48+G.b[i]);g+=String.fromCharCode(48+Math.min(79,G.gar[i]))}else{o+='#';b+='0';g+='0'}}
  return J({t:'s',tk:G.t,win:G.win,over:G.over,o,b,g,gold:p.gold|0,inc:+(p.inc||0).toFixed(1),units:p.units,rc:rcost(p),ev:p.ev.splice(0),
    ps:slots.map(s=>({n:s.name,c:s.tiles,d:s.dead,k:s.k}))})}
const push=p=>{if(p.ws&&p.ws.readyState===1)p.ws.send(view(p))};
const srv=http.createServer((q,r)=>{if(q.url==='/healthz'){r.end('ok');return}if(q.url.split('?')[0]!=='/'){r.writeHead(404);r.end();return}
  fs.readFile(path.join(__dirname,'index.html'),(e,d)=>{r.writeHead(e?500:200,{'content-type':'text/html; charset=utf-8'});r.end(d)})});
const wss=new WebSocketServer({server:srv});
wss.on('connection',ws=>{ws.on('error',()=>{});ws.isAlive=true;ws.on('pong',()=>{ws.isAlive=true});const p=slots.find(s=>!s.ws);if(!p){ws.send(J({t:'full'}));return ws.close()}
  p.ws=ws;ws.send(J(init(p)));
  ws.on('message',d=>{try{const m=JSON.parse(d);
    if(m.t==='name'){p.name=String(m.n).slice(0,12)||p.name;if(!p.set&&m.k>=0&&m.k<4)p.k=m.k|0;p.set=1}else act(p,m);push(p)}catch(e){}});
  ws.on('close',()=>{if(p.ws===ws){p.ws=null;p.name='Bot '+(p.id+1);p.set=0}})});
process.on('uncaughtException',e=>console.error(e));reset();setInterval(()=>{try{tick();slots.forEach(push)}catch(e){console.error(e)}},1000);
setInterval(()=>wss.clients.forEach(c=>{if(!c.isAlive)return c.terminate();c.isAlive=false;c.ping()}),15000);
srv.listen(process.env.PORT||3000,()=>console.log('Archon up'));
