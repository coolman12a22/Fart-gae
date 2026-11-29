// Archon: Island Conquest v2. Authoritative multiplayer server (Node 18+, ws). Deploy on Render.
const http=require('http'),fs=require('fs'),path=require('path'),{WebSocketServer}=require('ws');
const W=150,H=100,N=W*H,WIN=.4,R=Math.random,J=JSON.stringify;
// terrain 0 water 1 grass 2 forest 3 mountain 4 desert 5 beach
const BASE=[0,.5,.4,.6,.2,.3],DEF=[0,1,1.4,1.8,1,1],CLAIM=[0,1,1,2,1,1];
// buildings id:[cost,gold/s] 1 village 2 barracks 3 fortress 4 farm 5 market 6 mine 7 watchtower 8 castle 9 port 10 academy; 11 = neutral ruin
const BD={1:[60,3],2:[90,0],3:[120,0],4:[40,1.5],5:[140,4],6:[80,5],7:[50,0],8:[250,1],9:[90,2],10:[150,0],12:[110,0],13:[180,0],14:[130,0],15:[400,0]},BDEF={3:1.6,8:2.4,12:2},VIS={7:5,8:3,14:8};
const slots=[0,1,2,3].map(id=>({id,name:'Bot '+(id+1),k:id,ws:null,gold:0,inc:0,tiles:1,units:0,ac:0,dead:false,ev:[],army:0,ic:id,hq:-1,exp:-1,cd:0,fl:[]}));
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
// items bought with gold and used on a target tile. 4 and 5 need a Nuke Silo (building 15)
const IT={1:['Reinforce',120],2:['Scout Flare',60],3:['Shield',150],4:['Missile',220],5:['Nuke',700]};
const area=(j,r)=>{const x=j%W,y=j/W|0,o=[];for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){if(Math.abs(dx)+Math.abs(dy)>r)continue;const X=x+dx,Y=y+dy;if(X>=0&&X<W&&Y>=0&&Y<H)o.push(Y*W+X)}return o};
function reset(){const map=genMap(R()*1e9|0);
  G={t:0,over:0,win:'',map,own:new Array(N).fill(-1),b:new Array(N).fill(0),sh:new Array(N).fill(0),fx:[],land:map.filter(v=>v).length};
  for(const p of slots){p.gold=120;p.inc=0;p.tiles=1;p.dead=false;p.ev=[];p.army=15;p.units=15;p.exp=-1;p.cd=0;p.fl=[];if(!p.ws)p.k=R()*4|0;const i=spawn(map,p.id);G.own[i]=p.id;G.b[i]=8;p.hq=i;if(p.ws&&p.ws.readyState===1)p.ws.send(J(init(p)))}
  for(let n=0;n<70;n++){const i=R()*N|0;if(map[i]&&G.own[i]<0&&!G.b[i])G.b[i]=11}}
const ok=(i,t)=>{const m=G.map[i];return t===4?m===1:t===6?m===3||m===4:t===9?nb(i).some(j=>!G.map[j]):true};
const rcost=p=>20-Math.min(9,p.ac*3)-(p.k===1?4:0);
// One shared army per player. Tile defence = terrain x building x kingdom x cohesion x shield, plus army spread over your land
const defOf=j=>{const{map,b,own,sh}=G,q=slots[own[j]];return(3+q.army/Math.max(8,q.tiles)*2)*DEF[map[j]]*(BDEF[b[j]]||1)*(q.k===2?1.25:1)*(1+.06*nb(j).filter(s=>own[s]===own[j]).length)*(sh[j]>G.t?3:1)};
const art=(p,j)=>{let n=0;const x=j%W,y=j/W|0;for(let i=0;i<N&&n<3;i++)if(G.b[i]===13&&G.own[i]===p.id&&Math.abs(i%W-x)<=6&&Math.abs((i/W|0)-y)<=6)n++;return n};
function fight(p,j,n,fl){const{own,b}=G,q=slots[own[j]],a=n*(.9+R()*.2)*(p.k===1?1.15:1)*(1+.12*fl+.15*art(p,j)),d=defOf(j);
  if(a>d){const bb=b[j];q.ev.push('Lost a tile to '+p.name);p.army=Math.max(0,p.army-Math.min(n,d));q.army=Math.max(0,q.army-d*.3);own[j]=p.id;
    if(BD[bb]){const g=BD[bb][0]>>1;p.gold+=g;p.ev.push('Plundered '+g+' gold');if(bb!==8&&R()<.4)b[j]=0}return 1}
  p.army=Math.max(0,p.army-n*.6);q.army=Math.max(0,q.army-a*.4);return 0}
function take(p,j,quiet){const{own,b,map}=G,say=s=>{if(!quiet)p.ev.push(s);return 0};if(j<0||j>=N||!map[j]||own[j]===p.id)return 0;
  let src=nb(j).filter(s=>own[s]===p.id);
  if(!src.length&&nb(j).some(s=>!map[s])){const x=j%W,y=j/W|0;for(let i=0;i<N;i++)if(own[i]===p.id&&b[i]===9&&Math.abs(i%W-x)<=9&&Math.abs((i/W|0)-y)<=9)src.push(i)}
  if(!src.length)return say('Pick land next to your territory, or a coast within 9 tiles of your Port');
  if(own[j]<0){const c=p.k===2&&map[j]===3?1:CLAIM[map[j]],need=Math.max(0,c-p.army),cost=need*rcost(p);
    if(p.gold<cost)return say('Need '+Math.ceil(cost)+' gold for the units');
    p.gold-=cost;p.army=p.army+need-c+(p.k===3?1:0);own[j]=p.id;
    if(b[j]===11){const g=80+R()*120|0;p.gold+=g;b[j]=0;say('Ancient ruins: +'+g+' gold')}return 1}
  if(p.army<2)return say('Not enough units. Recruit more');
  const n=Math.max(1,Math.floor(p.army*.4));return fight(p,j,n,Math.min(3,src.length-1))?(say('Captured!'),1):say('Attack repelled')}
function use(p,n,j){const it=IT[n];if(!it)return;const{own,b,map}=G,say=s=>p.ev.push(s);if(p.gold<it[1])return say('Need '+it[1]+' gold');
  if(n===1){p.gold-=it[1];p.army=Math.min(999,p.army+30);return say('Reinforcements arrived: +30 units')}
  if(j<0||j>=N||!map[j])return say('Pick a target tile');
  if(n===2){p.gold-=it[1];p.fl.push({i:j,t:G.t+25});G.fx.push({i:j,k:'flare',t:G.t});return}
  if(n===3){if(own[j]!==p.id)return say('Shield your own tile');p.gold-=it[1];for(const s of area(j,1))if(own[s]===p.id)G.sh[s]=G.t+30;G.fx.push({i:j,k:'shield',t:G.t});return say('Shield up for 30s')}
  let silo=0;for(let i=0;i<N&&!silo;i++)if(own[i]===p.id&&b[i]===15)silo=1;
  if(!silo)return say('Build a Nuke Silo first');if(p.cd>G.t)return say('Silo reloading: '+(p.cd-G.t)+'s');if(own[j]===p.id)return say('Pick an enemy or neutral tile');
  p.gold-=it[1];p.cd=G.t+(n===5?60:20);G.fx.push({i:j,k:n===5?'nuke':'missile',t:G.t});const hit=new Set();
  for(const s of area(j,n===5?3:1)){if(!map[s])continue;if(own[s]>=0)hit.add(own[s]);if(n===5){own[s]=-1;b[s]=0}else if(b[s]!==8&&b[s]!==11)b[s]=0}
  for(const o of hit){const q=slots[o];q.army*=n===5?.7:.9;q.ev.push((n===5?'NUKE':'Missile')+' strike by '+p.name+'!')}
  say(n===5?'Nuke launched':'Missile launched')}
// m.t: take{j} claim/attack | exp{j} auto-expand toward a spot (-1 cancels) | item{n,j} | build{i,b} | recruit{i,n}
function act(p,m){if(G.over||p.dead)return;const i=m.i|0,j=m.j|0,{own,b}=G;
  if(m.t==='take')take(p,j);
  else if(m.t==='exp'){p.exp=j>=0&&j<N&&G.map[j]&&m.j>=0?j:-1;if(p.exp>=0)p.ev.push('Expanding toward that block')}
  else if(m.t==='item')use(p,m.n|0,m.j==null?-1:j);
  else if(m.t==='build'){if(i<0||i>=N||own[i]!==p.id)return;const c=BD[m.b];if(c&&!b[i]&&p.gold>=c[0]&&ok(i,m.b)){p.gold-=c[0];b[i]=m.b}}
  else if(m.t==='recruit'){if(i<0||i>=N||own[i]!==p.id)return;const big=b[i]===2||b[i]===8,c=rcost(p)*(big?2:1);
    for(let k=Math.min(25,(m.n|0)||1);k>0;k--){if(p.gold<c){p.ev.push('Need '+c+' gold');break}if(p.army>=999)break;p.gold-=c;p.army+=big?3:1}}}
// auto-expand: each second claim the frontier tiles nearest the target spot; stops when the spot is yours or it can't get closer
function expand(p){const t=p.exp,own=G.own;if(own[t]===p.id){p.exp=-1;p.ev.push('Expansion complete');return}
  const tx=t%W,ty=t/W|0,dist=a=>Math.hypot(a%W-tx,(a/W|0)-ty),c=[],seen=new Set();let dm=1e9;
  for(let i=0;i<N;i++)if(own[i]===p.id){dm=Math.min(dm,dist(i));for(const j of nb(i))if(G.map[j]&&own[j]<0&&!seen.has(j)){seen.add(j);c.push(j)}}
  c.sort((a,b)=>dist(a)-dist(b));if(!c.length||dist(c[0])>=dm){p.exp=-1;p.ev.push('Cannot get closer to that spot by land');return}
  let n=3+(p.tiles/12|0);for(const j of c){if(n--<=0||dist(j)>dm+4)break;if(!take(p,j,1))break}}
// the army flag sits on your tile farthest from any unclaimed land
function hqOf(p){const d=new Int16Array(N).fill(-1),q=[];for(let i=0;i<N;i++)if(G.map[i]&&G.own[i]<0){d[i]=0;q.push(i)}
  if(!q.length)for(let i=0;i<N;i++)if(G.map[i]&&G.own[i]!==p.id){d[i]=0;q.push(i)}
  let best=-1,bd=-1;for(let h=0;h<q.length;h++){const i=q[h];if(G.own[i]===p.id&&d[i]>bd){bd=d[i];best=i}for(const j of nb(i))if(d[j]<0&&G.map[j]){d[j]=d[i]+1;q.push(j)}}
  if(p.hq>=0&&G.own[p.hq]===p.id&&d[p.hq]>=bd)return p.hq;return best>=0?best:p.hq}
function bot(p){const mine=[];for(let i=0;i<N;i++)if(G.own[i]===p.id)mine.push(i);const pick=()=>mine[R()*mine.length|0];
  if(p.gold>=50&&R()<.4)act(p,{t:'build',i:pick(),b:[1,1,4,4,2,2,5,6,7,3,9,10,8,12][R()*14|0]});
  if(p.gold>=60&&R()<.5)act(p,{t:'recruit',i:pick(),n:3});
  for(let k=0;k<6;k++){const i=pick(),o=nb(i).filter(j=>G.map[j]&&G.own[j]!==p.id&&(G.own[j]<0||defOf(j)*1.3<p.army*.4));if(o.length)take(p,o[R()*o.length|0],1)}}
function tick(){if(G.over){if(--G.over<1)reset();return}G.t++;
  const inc=[0,0,0,0],cnt=[0,0,0,0],ac=[0,0,0,0],tr=[0,0,0,0];
  for(let i=0;i<N;i++){const o=G.own[i];if(o<0)continue;const b=G.b[i];cnt[o]++;inc[o]+=BASE[G.map[i]]+(BD[b]?BD[b][1]:0)+(b===1?nb(i).filter(j=>G.b[j]===4&&G.own[j]===o).length:0);if(b===10)ac[o]++;if(b===2||b===8)tr[o]++}
  for(const p of slots){p.tiles=cnt[p.id];p.ac=ac[p.id];p.dead=!cnt[p.id];if(p.dead){p.army=0;p.units=0;p.exp=-1;continue}
    if(G.t%5===0)p.army=Math.min(999,p.army+tr[p.id]);p.units=Math.floor(p.army);
    p.inc=inc[p.id]*(p.k===0?1.25:1)-p.army*.05;p.gold=Math.max(0,p.gold+p.inc);p.fl=p.fl.filter(f=>f.t>G.t);
    if(!p.ws){if(G.t%2===0)bot(p);p.ev.length=0}
    if(p.exp>=0)expand(p);if(G.t%3===0)p.hq=hqOf(p)}
  G.fx=G.fx.filter(f=>G.t-f.t<3);
  const alive=slots.filter(p=>!p.dead),w=slots.find(p=>p.tiles>=G.land*WIN)||(alive.length===1&&alive[0]);
  if(w){G.win=w.name;G.over=15}}
function view(p){const vis=new Uint8Array(N),mark=(i,r)=>{const x0=i%W,y0=i/W|0;for(let y=-r;y<=r;y++)for(let x=-r;x<=r;x++){const X=x0+x,Y=y0+y;if(X>=0&&X<W&&Y>=0&&Y<H&&Math.abs(x)+Math.abs(y)<=r)vis[Y*W+X]=1}};
  for(let i=0;i<N;i++)if(G.own[i]===p.id)mark(i,VIS[G.b[i]]||2);for(const f of p.fl)mark(f.i,9);
  let o='',b='';const sh=[];
  for(let i=0;i<N;i++){if(vis[i]){o+=G.own[i]<0?'.':String.fromCharCode(48+G.own[i]);b+=String.fromCharCode(48+G.b[i]);if(G.sh[i]>G.t)sh.push(i)}else{o+='#';b+='0'}}
  return J({t:'s',tk:G.t,win:G.win,over:G.over,o,b,sh,ex:p.exp,gold:p.gold|0,inc:+(p.inc||0).toFixed(1),units:p.units|0,rc:rcost(p),cd:Math.max(0,p.cd-G.t),ev:p.ev.splice(0),fx:G.fx,
    ps:slots.map(s=>{const v=s.id===p.id||(s.hq>=0&&vis[s.hq]);return{n:s.name,c:s.tiles,d:s.dead,k:s.k,ic:s.ic,h:v?s.hq:-1,a:v?s.units|0:-1}})})}
const push=p=>{if(p.ws&&p.ws.readyState===1)p.ws.send(view(p))};
const srv=http.createServer((q,r)=>{if(q.url==='/healthz'){r.end('ok');return}if(q.url.split('?')[0]!=='/'){r.writeHead(404);r.end();return}
  fs.readFile(path.join(__dirname,'index.html'),(e,d)=>{r.writeHead(e?500:200,{'content-type':'text/html; charset=utf-8'});r.end(d)})});
const wss=new WebSocketServer({server:srv});
wss.on('connection',ws=>{ws.on('error',()=>{});ws.isAlive=true;ws.on('pong',()=>{ws.isAlive=true});const p=slots.find(s=>!s.ws);if(!p){ws.send(J({t:'full'}));return ws.close()}
  p.ws=ws;ws.send(J(init(p)));
  ws.on('message',d=>{try{const m=JSON.parse(d);
    if(m.t==='name'){p.name=String(m.n).slice(0,12)||p.name;if(!p.set){if(m.k>=0&&m.k<4)p.k=m.k|0;if(m.ic>=0&&m.ic<12)p.ic=m.ic|0}p.set=1}else act(p,m);push(p)}catch(e){}});
  ws.on('close',()=>{if(p.ws===ws){p.ws=null;p.name='Bot '+(p.id+1);p.set=0;p.ic=p.id;p.exp=-1}})});
process.on('uncaughtException',e=>console.error(e));reset();setInterval(()=>{try{tick();slots.forEach(push)}catch(e){console.error(e)}},1000);
setInterval(()=>wss.clients.forEach(c=>{if(!c.isAlive)return c.terminate();c.isAlive=false;c.ping()}),15000);
srv.listen(process.env.PORT||3000,()=>console.log('Archon up'));
