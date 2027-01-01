'use strict';
/* ============================================================
   L'ÎLE DE SQUIDUU — recréation interactive originale
   Moteur WebGL2 autonome, île et personnages procéduraux.
   ============================================================ */
const $=id=>document.getElementById(id);
const canvas=$('gl');
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
const lerp=(a,b,t)=>a+(b-a)*t;
const smoothstep=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t);};
const TAU=Math.PI*2;
function fract(x){return x-Math.floor(x);}
function hash2(x,y){return fract(Math.sin(x*127.1+y*311.7)*43758.5453123);}
function vnoise(x,y){const ix=Math.floor(x),iy=Math.floor(y),fx=x-ix,fy=y-iy;const ux=fx*fx*(3-2*fx),uy=fy*fy*(3-2*fy);const a=hash2(ix,iy),b=hash2(ix+1,iy),c=hash2(ix,iy+1),d=hash2(ix+1,iy+1);return lerp(lerp(a,b,ux),lerp(c,d,ux),uy);}
function fbm(x,y){let s=0,a=.5,f=1;for(let i=0;i<4;i++){s+=a*vnoise(x*f,y*f);f*=2.03;x+=17.3;y-=9.1;a*=.5;}return s;}
function mulberry32(seed){let a=seed>>>0;return function(){a|=0;a=(a+0x6D2B79F5)|0;let t=Math.imul(a^(a>>>15),1|a);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;};}
function hex(h){h=h.replace('#','');return [parseInt(h.slice(0,2),16)/255,parseInt(h.slice(2,4),16)/255,parseInt(h.slice(4,6),16)/255];}
function shade(c,f){return [clamp(c[0]*f,0,1),clamp(c[1]*f,0,1),clamp(c[2]*f,0,1)];}
function mixc(a,b,t){return [lerp(a[0],b[0],t),lerp(a[1],b[1],t),lerp(a[2],b[2],t)];}
function vsub(a,b){return [a[0]-b[0],a[1]-b[1],a[2]-b[2]];}
function vadd(a,b){return [a[0]+b[0],a[1]+b[1],a[2]+b[2]];}
function vscale(a,s){return [a[0]*s,a[1]*s,a[2]*s];}
function vdot(a,b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
function vcross(a,b){return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];}
function vnorm(a){const l=Math.hypot(a[0],a[1],a[2])||1;return [a[0]/l,a[1]/l,a[2]/l];}

/* --- Matrices colonne-majuscules (WebGL) --- */
function m4id(){return new Float32Array([1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]);}
function m4mul(a,b){const o=new Float32Array(16);for(let c=0;c<4;c++){for(let r=0;r<4;r++){o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];}}return o;}
function m4persp(fovy,asp,n,f){const t=1/Math.tan(fovy/2);return new Float32Array([t/asp,0,0,0,0,t,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0]);}
function m4look(eye,center,up){const z=vnorm(vsub(eye,center));const x=vnorm(vcross(up,z));const y=vcross(z,x);return new Float32Array([x[0],y[0],z[0],0,x[1],y[1],z[1],0,x[2],y[2],z[2],0,-vdot(x,eye),-vdot(y,eye),-vdot(z,eye),1]);}
function m4T(x,y,z){const m=m4id();m[12]=x;m[13]=y;m[14]=z;return m;}
function m4S(x,y,z){const m=m4id();m[0]=x;m[5]=y;m[10]=z;return m;}
function m4RX(a){const c=Math.cos(a),s=Math.sin(a);return new Float32Array([1,0,0,0,0,c,s,0,0,-s,c,0,0,0,0,1]);}
function m4RY(a){const c=Math.cos(a),s=Math.sin(a);return new Float32Array([c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]);}
function m4RZ(a){const c=Math.cos(a),s=Math.sin(a);return new Float32Array([c,s,0,0,-s,c,0,0,0,0,1,0,0,0,0,1]);}
function m4TRS(x,y,z){return m4T(x,y,z);}
function m4point(m,v){return [m[0]*v[0]+m[4]*v[1]+m[8]*v[2]+m[12],m[1]*v[0]+m[5]*v[1]+m[9]*v[2]+m[13],m[2]*v[0]+m[6]*v[1]+m[10]*v[2]+m[14]];}
function m4project(m,v){const x=v[0],y=v[1],z=v[2];const w=m[3]*x+m[7]*y+m[11]*z+m[15];return [(m[0]*x+m[4]*y+m[8]*z+m[12])/w,(m[1]*x+m[5]*y+m[9]*z+m[13])/w,w];}

/* --- Relief de l'île --- */
const ISL={cx:-2,cz:5};
function shoreR(theta){return 29.5+2.1*Math.sin(3*theta+0.8)+1.2*Math.sin(5*theta-0.4)+0.6*Math.sin(8*theta+1.7);}
function terrainHeight(x,z){
  const dx=x-ISL.cx,dz=z-ISL.cz,r=Math.hypot(dx,dz),th=Math.atan2(dz,dx);
  const d=shoreR(th)-r;
  const land=smoothstep(-1.2,7,d);
  let h=-1.55+land*4.35;
  const inland=smoothstep(6,22,d);
  h+=inland*(0.28+(fbm(x*.09+13.7,z*.09+4.1)-.5)*2.4);
  h+=10.5*Math.exp(-((x+5)*(x+5)/52+(z-1)*(z-1)/62));
  h+=4.0*Math.exp(-((x+11)*(x+11)/25+(z-4)*(z-4)/32));
  // Clairière plate du camp
  const w=1-smoothstep(3.8,7.2,Math.hypot(x-7.8,z-22.2));
  h=h*(1-w)+1.84*w;
  return h;
}
function terrainSlope(x,z){const e=.35;const nx=terrainHeight(x-e,z)-terrainHeight(x+e,z);const nz=terrainHeight(x,z-e)-terrainHeight(x,z+e);const l=Math.hypot(nx,2*e,nz);return 1-(2*e/l);}
function terrainColor(x,z,h,slope){
  const n=fbm(x*.28+3.7,z*.28-8.2),n2=fbm(x*.11-5.1,z*.11+2.4);
  const wet=hex('#8d7a60'),sandA=hex('#d7b47d'),sandB=hex('#e7c68d');
  if(h<0.25)return mixc(wet,sandA,smoothstep(-.35,.25,h));
  if(h<2.02)return mixc(sandA,sandB,smoothstep(.1,1.8,h)+((n-.5)*.25));
  const sand=mixc(sandA,sandB,n);
  let grass=mixc(hex('#3c6b2f'),hex('#6b963e'),clamp(n*.9+n2*.45-.08,0,1));
  let c=mixc(sand,grass,smoothstep(2.02,2.34,h));
  const rock=hex('#57504b'),rock2=hex('#7d7165'),basalt=hex('#3c3837');
  let rockMix=Math.max(smoothstep(.32,.62,slope),smoothstep(7.4,10.2,h)*.9);
  rockMix=clamp(rockMix+ (n-.5)*.13*smoothstep(4,8,h),0,1);
  let rc=mixc(rock,rock2,clamp(n2*1.15-.08,0,1));
  if(h>9.8)rc=mixc(rc,basalt,smoothstep(9.8,14,h));
  c=mixc(c,rc,rockMix);
  // mousse / herbe sur les pentes moyennes
  c=mixc(c,grass,clamp((1-smoothstep(3.0,6.5,h))*.25*(1-smoothstep(.36,.58,slope)),0,1));
  return c;
}

/* --- Constructeur de maillages statiques --- */
class MB{
  constructor(){this.p=[];this.n=[];this.c=[];}
  tri(a,b,c,col,na,nb,nc){
    if(!na){const n=vnorm(vcross(vsub(b,a),vsub(c,a)));na=nb=nc=n;}
    this.p.push(a[0],a[1],a[2],b[0],b[1],b[2],c[0],c[1],c[2]);
    this.n.push(na[0],na[1],na[2],nb[0],nb[1],nb[2],nc[0],nc[1],nc[2]);
    this.c.push(col[0],col[1],col[2],col[0],col[1],col[2],col[0],col[1],col[2]);
  }
  quad(a,b,c,d,col){this.tri(a,b,c,col);this.tri(a,c,d,col);}
  addSphere(center,rad,col,seg=8,rings=6,opt={}){
    const pts=[];const seed=opt.seed||1;const j=opt.jitter||0;
    for(let i=0;i<=rings;i++){
      const v=i/rings,phi=-Math.PI/2+v*Math.PI,cp=Math.cos(phi),sp=Math.sin(phi);
      const row=[];
      for(let k=0;k<seg;k++){const th=k/seg*TAU;let f=1+j*(Math.sin(th*3+seed*1.7+v*7+phi*2)*.55+Math.cos(th*5-seed*.9+v*11)*.45);
        row.push([center[0]+cp*Math.cos(th)*rad[0]*f,center[1]+sp*rad[1]*f,center[2]+cp*Math.sin(th)*rad[2]*f]);}
      pts.push(row);
    }
    for(let i=0;i<rings;i++)for(let k=0;k<seg;k++){
      const k2=(k+1)%seg,a=pts[i][k],b=pts[i+1][k],c=pts[i+1][k2],d=pts[i][k2];
      let cc=col;if(opt.var){const f=1+(hash2(i*3.1+k*.7,seed*2.3)-.5)*opt.var;cc=shade(col,f);}
      if(i===0)this.tri(a,b,c,cc);else if(i===rings-1)this.tri(a,b,d,cc);else this.quad(a,b,c,d,cc);
    }
  }
  addCylinder(a,b,r1,r2,col,sides=8,caps=true,seed=1){
    const axis=vnorm(vsub(b,a));let ref=Math.abs(axis[1])>.92?[1,0,0]:[0,1,0];const u=vnorm(vcross(axis,ref)),v=vcross(axis,u);
    const ringA=[],ringB=[];
    for(let k=0;k<sides;k++){const th=k/sides*TAU,cu=Math.cos(th),su=Math.sin(th);const off=[u[0]*cu+v[0]*su,u[1]*cu+v[1]*su,u[2]*cu+v[2]*su];
      ringA.push([a[0]+off[0]*r1,a[1]+off[1]*r1,a[2]+off[2]*r1]);ringB.push([b[0]+off[0]*r2,b[1]+off[1]*r2,b[2]+off[2]*r2]);}
    for(let k=0;k<sides;k++){const k2=(k+1)%sides;let cc=col;if(sides>6){cc=shade(col,.92+.11*hash2(k*1.7+seed,seed*.3));}this.quad(ringA[k],ringB[k],ringB[k2],ringA[k2],cc);}
    if(caps){for(let k=1;k<sides-1;k++){this.tri(ringA[0],ringA[k+1],ringA[k],shade(col,.84));this.tri(ringB[0],ringB[k],ringB[k+1],shade(col,1.03));}}
  }
  addBox(center,size,yaw,col,shadeAmt=0){
    const c=Math.cos(yaw),s=Math.sin(yaw);const hx=size[0]/2,hy=size[1]/2,hz=size[2]/2;
    const L=[[-hx,-hy,-hz],[hx,-hy,-hz],[hx,hy,-hz],[-hx,hy,-hz],[-hx,-hy,hz],[hx,-hy,hz],[hx,hy,hz],[-hx,hy,hz]];
    const P=L.map(p=>[center[0]+p[0]*c+p[2]*s,center[1]+p[1],center[2]-p[0]*s+p[2]*c]);
    const faces=[[0,1,2,3,.86],[4,5,6,7,1.03],[0,4,7,3,.94],[1,5,6,2,.9],[3,2,6,7,1.06],[0,1,5,4,.8]];
    for(const f of faces){const cc=shade(col,f[4]+shadeAmt);this.quad(P[f[0]],P[f[1]],P[f[2]],P[f[3]],cc);}
  }
  build(){return {pos:new Float32Array(this.p),nor:new Float32Array(this.n),col:new Float32Array(this.c),count:this.p.length/3};}
}

/* ============================================================
   Décor de l'île : palmiers, forêt tropicale, rochers, camp
   ============================================================ */
function addPalm(mb,x,z,h,leanAng,leanAmt,seed,rnd){
  const gy=terrainHeight(x,z);if(gy<0.05)return;
  const segs=7,pts=[];
  for(let i=0;i<=segs;i++){const t=i/segs;pts.push([x+Math.sin(leanAng)*leanAmt*t*t,gy+h*t+.05*t, z+Math.cos(leanAng)*leanAmt*t*t]);}
  const trunkA=hex('#735238'),trunkB=hex('#9a7550');
  for(let i=0;i<segs;i++){const r1=lerp(.24,.105,i/segs),r2=lerp(.24,.105,(i+1)/segs);mb.addCylinder(pts[i],pts[i+1],r1,r2,mixc(trunkA,trunkB,.25+.35*rnd()+i*.03),7,false,seed+i*3);}
  const cr=pts[segs],fr=9;
  for(let k=0;k<fr;k++){
    const ang=k/fr*TAU+seed*.73+(rnd()-.5)*.3,len=h*(.41+rnd()*.11),dx=Math.cos(ang),dz=Math.sin(ang),px=-dz,pz=dx;
    const seg=5,left=[],right=[];
    for(let i=0;i<=seg;i++){
      const t=i/seg;const along=len*t;const droop=.18+Math.sin(t*Math.PI*.74)*.82-t*t*1.27;
      const width=(.10+.48*Math.sin(Math.PI*Math.min(1,t*.92+.055)))*(.82+rnd()*.15);
      const cx=cr[0]+dx*along,cy=cr[1]+droop,cz=cr[2]+dz*along;
      left.push([cx+px*width,cy-Math.abs(width)*.16,cz+pz*width]);
      right.push([cx-px*width,cy-Math.abs(width)*.16,cz-pz*width]);
    }
    const base=mixc(hex('#285c2d'),hex('#79aa43'),.22+.52*rnd());
    for(let i=0;i<seg;i++){
      const t=(i+.5)/seg,cc=shade(base,.78+.38*t+(rnd()-.5)*.12);
      mb.quad(left[i],right[i],right[i+1],left[i+1],cc);
    }
  }
}
function addTree(mb,x,z,h,r,seed,rnd){
  const gy=terrainHeight(x,z);if(gy<1.1)return;
  const lean=(rnd()-.5)*.55;
  mb.addCylinder([x,gy-.15,z],[x+lean,gy+h,z+(rnd()-.5)*.35],.19+r*.025,.10+r*.012,hex('#513b2b'),8,false,seed);
  const cy=gy+h+r*.15;
  const pal=[hex('#245d33'),hex('#34743a'),hex('#4d8a3c'),hex('#619d45')];
  const count=5+Math.floor(rnd()*2);
  mb.addSphere([x+lean,cy,z],[r*.82,r*.68,r*.82],shade(pal[1],.82+rnd()*.28),8,5,{var:.26,seed:seed+1,jitter:.06});
  for(let k=0;k<count;k++){
    const a=k/count*TAU+rnd()*.5,rad=r*(.42+rnd()*.18);
    const ox=Math.cos(a)*rad,oz=Math.sin(a)*rad,oy=(rnd()-.35)*r*.55;
    const col=shade(pal[Math.floor(rnd()*pal.length)],.84+rnd()*.3);
    mb.addSphere([x+lean+ox,cy+oy,z+oz],[r*.62,r*.48,r*.62],col,7,4,{var:.24,seed:seed+k*2+3,jitter:.05});
  }
}
function addBush(mb,x,z,r,seed,rnd){
  const gy=terrainHeight(x,z);if(gy<1.0)return;
  const pal=[hex('#2e6934'),hex('#3f7c39'),hex('#568f3d'),hex('#6b9d43')];
  const n=2+Math.floor(rnd()*2);
  for(let k=0;k<n;k++){
    const ox=(rnd()-.5)*r*.9,oz=(rnd()-.5)*r*.9,rr=r*(.55+rnd()*.3);
    mb.addSphere([x+ox,gy+rr*.52,z+oz],[rr,rr*.68,rr],shade(pal[Math.floor(rnd()*pal.length)],.82+rnd()*.32),6,4,{var:.25,seed:seed+k*4+1,jitter:.04});
  }
}
function addRock(mb,x,z,r,seed,rnd,opt={}){
  const gy=terrainHeight(x,z);const cy=Math.max(gy,-.22)+r*(.22+rnd()*.2);
  const pal=[hex('#4b4744'),hex('#635b55'),hex('#766c62'),hex('#888078')];
  const col=shade(pal[Math.floor(rnd()*pal.length)],.82+rnd()*.3);
  const rx=r*(.85+rnd()*.3),ry=r*(.52+rnd()*.3),rz=r*(.85+rnd()*.3);
  mb.addSphere([x,cy,z],[rx,ry,rz],col,7,5,{jitter:.27,var:.19,seed});
  if(opt.moss&&rnd()>.35)mb.addSphere([x+rx*.02,cy+ry*.54,z-rz*.05],[rx*.72,ry*.25,rz*.7],shade(hex('#4d7434'),.85+rnd()*.2),6,3,{jitter:.16,var:.18,seed:seed+5});
}
function addTuft(mb,x,z,rnd){
  const gy=terrainHeight(x,z);if(gy<2.1)return;
  const n=3+Math.floor(rnd()*3),base=mixc(hex('#477d34'),hex('#86a948'),.15+rnd()*.65);
  for(let k=0;k<n;k++){
    const a=rnd()*TAU,rad=.04+rnd()*.09,len=.28+rnd()*.48;
    const bx=x+Math.cos(a)*rad,bz=z+Math.sin(a)*rad;
    const tx=x+Math.cos(a)*(rad+len*.38),tz=z+Math.sin(a)*(rad+len*.38);
    const px=Math.cos(a+1.57)*.055,pz=Math.sin(a+1.57)*.055;
    mb.tri([bx-px,gy+.01,bz-pz],[bx+px,gy+.01,bz+pz],[tx,gy+len,tz],shade(base,.8+rnd()*.35));
  }
}
function rotLocal(cx,cz,yaw,lx,lz){const c=Math.cos(yaw),s=Math.sin(yaw);return [cx+c*lx+s*lz,cz-s*lx+c*lz];}
function buildStatic(){
  const mb=new MB(),rnd=mulberry32(236618);
  const palms=[[2.4,24.0,7.3,1.2,.9],[13.7,26.3,7.9,2.4,1.05],[3.9,19.2,6.4,.4,.75],[12.9,19.6,7.2,3.6,.95],[.7,20.8,5.9,2,.8],[15.0,20.8,6.6,1.5,.85],[6.2,17.9,6.9,4,.65],[10.6,16.0,5.8,1,.75],[17.4,19.0,6.5,2.8,.7],[-1.6,24.3,6.3,.5,.75],[-5.8,19.8,5.7,1.6,.65],[1.7,15.2,5.6,2.3,.55],[-11.5,22.8,5.2,2.9,.6],[19.5,16.1,5.9,4.3,.55]];
  palms.forEach((p,i)=>addPalm(mb,p[0],p[1],p[2],p[3],p[4],i+3,rnd));
  let added=0,tries=0;
  while(added<13&&tries++<700){const x=lerp(-27,25,rnd()),z=lerp(-18,32,rnd());const gy=terrainHeight(x,z),sl=terrainSlope(x,z);
    if(gy<.7||gy>3.6||sl>.26)continue;if(Math.hypot(x-7.8,z-22.2)<8.2||Math.hypot(x-9.4,z-28.6)<4.4)continue;
    if(palms.some(p=>Math.hypot(x-p[0],z-p[1])<3.2))continue;
    addPalm(mb,x,z,5.0+rnd()*2.8,rnd()*TAU,.5+rnd()*.8,40+added,rnd);added++;
  }
  added=0;tries=0;const trees=[];
  while(added<36&&tries++<1600){const x=lerp(-27,24,rnd()),z=lerp(-17,30,rnd());const gy=terrainHeight(x,z),sl=terrainSlope(x,z);
    if(gy<2.2||gy>9.3||sl>.43)continue;if(Math.hypot(x-7.8,z-22.2)<8.0||Math.hypot(x-9.4,z-28.6)<4.0)continue;
    if(trees.some(p=>Math.hypot(x-p[0],z-p[1])<2.5)||palms.some(p=>Math.hypot(x-p[0],z-p[1])<2.3))continue;
    if(Math.hypot(x-11.26,z-18.3)<3.2||Math.hypot(x-17,z-23.2)<3.0)continue;
    const h=3.8+rnd()*3.0,r=1.55+rnd()*1.15;addTree(mb,x,z,h,r,100+added,rnd);trees.push([x,z]);added++;
  }
  added=0;tries=0;
  while(added<92&&tries++<1700){const x=lerp(-28,26,rnd()),z=lerp(-19,32,rnd());const gy=terrainHeight(x,z),sl=terrainSlope(x,z);
    if(gy<1.25||gy>7.5||sl>.55)continue;if(Math.hypot(x-7.8,z-22.2)<4.9)continue;
    if(Math.hypot(x-11.26,z-18.3)<1.7||Math.hypot(x-17,z-23.2)<1.6)continue;
    addBush(mb,x,z,.38+rnd()*.55,300+added,rnd);added++;
  }
  added=0;tries=0;
  while(added<44&&tries++<1300){const x=lerp(-31,27,rnd()),z=lerp(-22,35,rnd());const dx=x-ISL.cx,dz=z-ISL.cz,r=Math.hypot(dx,dz),d=shoreR(Math.atan2(dz,dx))-r;
    if(d<-2.1||d>2.4||rnd()>.8)continue;if(Math.hypot(x-9.4,z-28.6)<1.8)continue;
    addRock(mb,x,z,.22+rnd()*.82,500+added,rnd,{moss:rnd()>.55});added++;
  }
  added=0;tries=0;
  while(added<20&&tries++<500){const x=lerp(-26,23,rnd()),z=lerp(-16,29,rnd());const gy=terrainHeight(x,z);
    if(gy<1.2||gy>8.6)continue;if(Math.hypot(x-7.8,z-22.2)<6.5)continue;addRock(mb,x,z,.25+rnd()*.72,600+added,rnd,{moss:rnd()>.35});added++;
  }
  addRock(mb,13.0,16.8,2.35,701,rnd);addRock(mb,14.2,18.35,1.75,702,rnd);addRock(mb,12.0,16.45,1.45,703,rnd);
  addRock(mb,13.55,17.45,1.55,704,rnd);addRock(mb,11.85,17.05,1.05,705,rnd);
  for(let i=0;i<5;i++){const a=2.05+i*.28,r=1.05+i*.1;addTuft(mb,11.0+Math.cos(a)*r,18.3+Math.sin(a)*r,rnd);}
  added=0;tries=0;
  while(added<240&&tries++<1800){const x=lerp(-26,24,rnd()),z=lerp(-17,30,rnd());const gy=terrainHeight(x,z),sl=terrainSlope(x,z);
    if(gy<2.2||gy>6.6||sl>.52)continue;if(Math.hypot(x-7.8,z-22.2)<3.9)continue;addTuft(mb,x,z,rnd);added++;
  }
  const logs=[[3.2,27.5,4.6,28.1,.10],[12.0,27.8,13.9,28.35,.12],[-4.2,25.3,-2.6,25.8,.11],[15.1,24.6,16.6,24.25,.09],[5.7,28.9,6.8,28.55,.08]];
  for(const l of logs){const a=[l[0],terrainHeight(l[0],l[1])+l[4],l[1]],b=[l[2],terrainHeight(l[2],l[3])+l[4],l[3]];mb.addCylinder(a,b,l[4],l[4]*.82,hex('#88745f'),7,true,l[0]*3);}

  /* ---------- Campement ---------- */
  const scx=7.0,scz=21.3,sw=3.15,sd=2.55,sgy=terrainHeight(scx,scz);
  const cols=6,rows=4,grid=[];
  for(let i=0;i<=cols;i++){grid[i]=[];for(let j=0;j<=rows;j++){
    const lx=-sw/2+sw*i/cols,lz=-sd/2+sd*j/rows;const wpos=rotLocal(scx,scz,0,lx,lz);
    const h=lerp(2.15,2.73,1-j/rows)-.14*Math.sin(Math.PI*i/cols)*Math.sin(Math.PI*j/rows);
    grid[i][j]=[wpos[0],sgy+h,wpos[1]];
  }}
  const clothA=hex('#20242e'),clothB=hex('#2c303d');
  for(let i=0;i<cols;i++)for(let j=0;j<rows;j++){
    const t=j/rows;const cc=shade(mixc(clothA,clothB,.2+.35*t),.9+.1*hash2(i*3.1,j*1.7));
    mb.quad(grid[i][j],grid[i+1][j],grid[i+1][j+1],grid[i][j+1],cc);
  }
  for(let i=0;i<cols;i++){const a=[grid[i][0][0],sgy+.02,grid[i][0][2]],b=[grid[i+1][0][0],sgy+.02,grid[i+1][0][2]],c=grid[i+1][0],d=grid[i][0];mb.quad(a,b,c,d,shade(clothA,.85+.1*hash2(i,4.4)));}
  const posts=[[-sw/2,-sd/2],[sw/2,-sd/2],[-sw/2,sd/2],[sw/2,sd/2]];
  posts.forEach((p,i)=>{const w=rotLocal(scx,scz,0,p[0],p[1]);const gy=terrainHeight(w[0],w[1]);const top=gy+(p[1]<0?2.72:2.16);mb.addCylinder([w[0],gy-.08,w[1]],[w[0],top,w[1]],.075,.058,hex('#68472f'),8,true,i+1);});
  const ridgeL=rotLocal(scx,scz,0,-sw/2,-sd/2),ridgeR=rotLocal(scx,scz,0,sw/2,-sd/2);
  mb.addCylinder([ridgeL[0],sgy+2.71,ridgeL[1]],[ridgeR[0],sgy+2.71,ridgeR[1]],.055,.055,hex('#5c3f2b'),7,true,4);
  function crate(x,z,sx,sy,sz,yaw,seed){const gy=terrainHeight(x,z);mb.addBox([x,gy+sy/2,z],[sx,sy,sz],yaw,hex('#8b623e'),(hash2(seed,1)-.5)*.08);const m=shade(hex('#5f4029'),.88);for(const off of [-.36,.36]){const p=rotLocal(x,z,yaw,0,off*sz);mb.addBox([p[0],gy+sy/2,p[1]],[sx*.94,sy*.10,.055],yaw,m);}}
  crate(4.95,22.75,.95,.72,.84,.16,1);crate(4.82,21.72,.62,.54,.62,-.22,2);crate(5.03,22.74,.68,.46,.62,.02,3);
  const bx=10.42,bz=21.0,bgy=terrainHeight(bx,bz);
  mb.addCylinder([bx,bgy,bz],[bx,bgy+.86,bz],.31,.33,hex('#765133'),12,true,9);
  for(const yy of [.15,.71])mb.addCylinder([bx,bgy+yy,bz],[bx,bgy+yy+.045,bz],.335,.335,hex('#2e3034'),12,false,10);
  const fx=9.28,fz=22.03,fgy=terrainHeight(fx,fz);
  mb.addSphere([fx,fgy+.015,fz],[.43,.035,.43],hex('#211d1c'),10,4,{jitter:.09,seed:3});
  for(let i=0;i<11;i++){const a=i/11*TAU+.2;addRock(mb,fx+Math.cos(a)*.61,fz+Math.sin(a)*.61,.18+((i*7)%5)*.025,900+i,rnd);}
  mb.addCylinder([fx-.43,fgy+.13,fz-.25],[fx+.38,fgy+.18,fz+.23],.095,.085,hex('#473023'),7,true,2);
  mb.addCylinder([fx+.35,fgy+.13,fz-.32],[fx-.28,fgy+.19,fz+.28],.085,.075,hex('#5b3a26'),7,true,3);
  mb.addCylinder([fx-.08,fgy+.15,fz-.42],[fx+.06,fgy+.17,fz+.43],.08,.07,hex('#39271f'),7,true,4);

  /* ---------- Radeau de Grok, échoué près du camp ---------- */
  const rcx=6.6,rcz=26.6,ryaw=-.22,rg=terrainHeight(rcx,rcz),deck=rg+.30;
  for(let i=0;i<8;i++){
    const lx=-.84+i*.24;const a=rotLocal(rcx,rcz,ryaw,lx,-1.55),b=rotLocal(rcx,rcz,ryaw,lx,1.55);
    mb.addCylinder([a[0],rg+.145,a[1]],[b[0],rg+.145,b[1]],.137,.137,mixc(hex('#765132'),hex('#9a6b42'),rnd()*.6+.2),8,true,i+rnd()*3);
  }
  for(const lz of [-1.03,1.03]){const a=rotLocal(rcx,rcz,ryaw,-1.02,lz),b=rotLocal(rcx,rcz,ryaw,1.02,lz);mb.addCylinder([a[0],rg+.055,a[1]],[b[0],rg+.055,b[1]],.082,.082,hex('#4c3324'),7,true,lz+2);}
  const mast=rotLocal(rcx,rcz,ryaw,-.70,-.65),mastTopY=deck+2.75;
  mb.addCylinder([mast[0],deck-.05,mast[1]],[mast[0],mastTopY,mast[1]],.075,.048,hex('#6b4b31'),9,true,5);
  const yardA=rotLocal(rcx,rcz,ryaw,-.70,1.20),yardB=rotLocal(rcx,rcz,ryaw,-.70,-.72);
  const sailCols=4,sailRows=5,sgrid=[];
  const dir=rotLocal(rcx,rcz,ryaw,1.0,0),dir0=rotLocal(rcx,rcz,ryaw,0,0);const sx=(dir[0]-dir0[0]),sz=(dir[1]-dir0[1]);
  for(let i=0;i<=sailCols;i++){sgrid[i]=[];for(let j=0;j<=sailRows;j++){
    const u=i/sailCols,v=j/sailRows;const along=u*1.55;const y=deck+2.68-v*1.95;const billow=Math.sin(u*Math.PI)*(.18+.10*Math.sin(v*Math.PI));
    sgrid[i][j]=[mast[0]+sx*along+sz*billow,y,mast[1]+sz*along-sx*billow];
  }}
  for(let i=0;i<sailCols;i++)for(let j=0;j<sailRows;j++){
    const v=(j+.5)/sailRows;const cc=shade(mixc(hex('#0b7c65'),hex('#18b892'),.45+.35*(1-v)),.88+.12*hash2(i*2.2,j*1.3));
    mb.quad(sgrid[i][j],sgrid[i+1][j],sgrid[i+1][j+1],sgrid[i][j+1],cc);
  }
  mb.addCylinder([yardA[0],deck+2.66,yardA[1]],[yardB[0],deck+2.66,yardB[1]],.045,.038,hex('#6b4b31'),7,true,7);
  const pga=rotLocal(rcx,rcz,ryaw,-.25,1.48),pgb=rotLocal(rcx,rcz,ryaw,-.48,.15);
  mb.addCylinder([pga[0],deck+.08,pga[1]],[pgb[0],deck+.10,pgb[1]],.032,.035,hex('#7c5b3d'),7,true,8);
  return {mb,deckGrok:deck,raft:{x:rcx,z:rcz,yaw:ryaw,ground:rg,deck},fire:{x:fx,z:fz,y:fgy},camp:{x:scx,z:scz,ground:sgy}};
}

/* ============================================================
   Moteur WebGL2 : programmes et shaders
   ============================================================ */
const gl=canvas.getContext('webgl2',{antialias:true,alpha:false,powerPreference:'high-performance'});
if(!gl){document.documentElement.classList.add('no3d');document.documentElement.classList.add('ready');throw new Error('WebGL2 indisponible');}
function compileShader(type,src){
  const s=gl.createShader(type);gl.shaderSource(s,src);gl.compileShader(s);
  if(!gl.getShaderParameter(s,gl.COMPILE_STATUS)){const log=gl.getShaderInfoLog(s);console.error('SHADER ERROR',log,src);throw new Error('Shader: '+log);}
  return s;
}
function makeProgram(vs,fs){
  const p=gl.createProgram();gl.attachShader(p,compileShader(gl.VERTEX_SHADER,vs));gl.attachShader(p,compileShader(gl.FRAGMENT_SHADER,fs));gl.linkProgram(p);
  if(!gl.getProgramParameter(p,gl.LINK_STATUS)){const log=gl.getProgramInfoLog(p);console.error('LINK ERROR',log);throw new Error('Link: '+log);}
  return p;
}
function locs(p,names){const o={};for(const n of names)o[n]=gl.getUniformLocation(p,n);return o;}

const VS_SKY=`#version 300 es
precision highp float;
out vec2 vUv;
void main(){vec2 p=vec2(float((gl_VertexID<<1)&2),float(gl_VertexID&2));vUv=p;gl_Position=vec4(p*2.-1.,1.,1.);}`;
const FS_SKY=`#version 300 es
precision highp float;
in vec2 vUv;out vec4 outColor;
uniform vec3 uFwd,uRight,uUp,uSunDir;
uniform float uTan,uAspect,uTime;
float hash21(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
float noise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hash21(i),hash21(i+vec2(1,0)),f.x),mix(hash21(i+vec2(0,1)),hash21(i+vec2(1,1)),f.x),f.y);}
float fbm(vec2 p){float a=.5,s=0.;for(int i=0;i<5;i++){s+=a*noise(p);p=p*2.03+vec2(11.3,7.1);a*=.5;}return s;}
void main(){
  vec2 uv=vUv*2.-1.;
  vec3 d=normalize(uFwd+uRight*uv.x*uAspect*uTan+uUp*uv.y*uTan);
  float h=d.y;
  vec3 zen=vec3(.055,.135,.265),mid=vec3(.235,.37,.545),hor=vec3(1.0,.67,.45);
  vec3 col=mix(hor,mid,smoothstep(-.015,.23,h));
  col=mix(col,zen,smoothstep(.08,.58,h));
  float sd=max(dot(d,uSunDir),0.);
  float band=exp(-abs(h)*7.5);
  col+=vec3(1.0,.36,.16)*pow(sd,5.)*.32;
  col+=vec3(1.0,.55,.26)*pow(sd,26.)*.36;
  col+=vec3(1.0,.81,.52)*pow(sd,160.)*.85;
  float disk=smoothstep(.99955,.99978,sd);
  col+=vec3(1.0,.92,.74)*disk*1.8;
  // nuages fins éclairés par le couchant
  if(h>.005){
    vec2 cuv=d.xz/(h+.16);
    float n=fbm(cuv*1.15+vec2(uTime*.0045,uTime*.0017));
    float n2=fbm(cuv*2.6-vec2(uTime*.003,0.));
    float cloud=smoothstep(.50,.73,n*.72+n2*.28)*smoothstep(.005,.13,h)*(1.-smoothstep(.62,.9,h));
    vec3 ccol=mix(vec3(.46,.36,.45),vec3(1.0,.68,.46),clamp(pow(sd,1.7)*1.1+.15,0.,1.));
    ccol=mix(ccol,vec3(.78,.52,.53),n2*.4);
    col=mix(col,ccol,cloud*.68);
  }
  // brume marine à l'horizon
  col=mix(col,vec3(.94,.70,.52),exp(-abs(h)*32.)*.23);
  outColor=vec4(clamp(col,0.,1.),1.);
}`;

const VS_SOLID=`#version 300 es
precision highp float;
layout(location=0) in vec3 aPos;layout(location=1) in vec3 aNor;layout(location=2) in vec3 aCol;
uniform mat4 uModel,uViewProj;
out vec3 vW,vN,vC;
void main(){vec4 w=uModel*vec4(aPos,1.);vW=w.xyz;vN=transpose(inverse(mat3(uModel)))*aNor;vC=aCol;gl_Position=uViewProj*w;}`;
const FS_SOLID=`#version 300 es
precision highp float;
in vec3 vW,vN,vC;out vec4 outColor;
uniform vec3 uColor,uSunDir,uSunCol,uSkyCol,uFirePos,uCamPos,uFogCol;
uniform float uEmissive;
void main(){
  vec3 N=normalize(vN);if(!gl_FrontFacing)N=-N;
  vec3 V=normalize(uCamPos-vW);
  float ndl=max(dot(N,uSunDir),0.);
  float wrap=clamp(dot(N,uSunDir)*.55+.45,0.,1.);
  vec3 base=vC*uColor;
  vec3 amb=mix(vec3(.17,.18,.22),uSkyCol,N.y*.5+.5);
  vec3 lit=base*(amb*.95+uSunCol*ndl*1.05+uSunCol*wrap*wrap*.12);
  vec3 tf=uFirePos-vW;float d2=dot(tf,tf);float att=1./(1.+.16*d2);
  float fdl=max(dot(N,normalize(tf)),0.);
  lit+=base*vec3(1.,.39,.10)*fdl*att*2.2;
  vec3 H=normalize(uSunDir+V);lit+=uSunCol*pow(max(dot(N,H),0.),46.)*.15;
  float rim=pow(1.-max(dot(N,V),0.),2.6);
  lit+=base*uSunCol*rim*.11;
  lit+=uColor*uEmissive;
  float dist=length(uCamPos-vW);float fog=1.-exp(-pow(max(dist-24.,0.)*.0105,2.));
  lit=mix(lit,uFogCol,fog*.30);
  outColor=vec4(clamp(lit,0.,1.),1.);
}`;

const VS_OCEAN=`#version 300 es
precision highp float;
layout(location=0) in vec3 aPos;uniform mat4 uViewProj;out vec3 vW;
void main(){vW=aPos;gl_Position=uViewProj*vec4(aPos,1.);}`;
const FS_OCEAN=`#version 300 es
precision highp float;
in vec3 vW;out vec4 outColor;
uniform vec3 uCamPos,uSunDir,uSunCol,uSkyCol,uFogCol;
uniform float uTime;
float hash21(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
float noise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hash21(i),hash21(i+vec2(1,0)),f.x),mix(hash21(i+vec2(0,1)),hash21(i+vec2(1,1)),f.x),f.y);}
void main(){
  vec2 p=vW.xz;float t=uTime;
  vec2 g=vec2(0.);
  vec2 d;float ph;float amp;
  d=normalize(vec2(.82,.57));ph=dot(p,d)*.52+t*1.05;amp=.075;g+=d*amp*cos(ph);
  d=normalize(vec2(-.44,.9));ph=dot(p,d)*.85+t*1.42;amp=.045;g+=d*amp*cos(ph);
  d=normalize(vec2(.93,-.36));ph=dot(p,d)*1.48+t*2.03;amp=.026;g+=d*amp*cos(ph);
  d=normalize(vec2(-.68,-.73));ph=dot(p,d)*2.55+t*2.55;amp=.013;g+=d*amp*cos(ph);
  d=normalize(vec2(.31,.95));ph=dot(p,d)*4.2+t*3.1;amp=.008;g+=d*amp*cos(ph);
  vec3 N=normalize(vec3(-g.x,1.,-g.y));
  vec3 V=normalize(uCamPos-vW);
  vec3 R=reflect(-V,N);R.y=abs(R.y);
  vec3 sky=mix(vec3(1.0,.67,.45),vec3(.20,.34,.52),pow(clamp(R.y,0.,1.),.52));
  // profondeur approximée par la distance au rivage
  vec2 q=p-vec2(-2.,5.);float r=length(q);float th=atan(q.y,q.x);
  float shore=29.5+2.1*sin(3.*th+.8)+1.2*sin(5.*th-.4)+.6*sin(8.*th+1.7);
  float dep=max(shore-r,0.);
  float shallow=exp(-dep*.34);
  vec3 deep=vec3(.03,.215,.30),turq=vec3(.09,.63,.59);
  vec3 base=mix(deep,turq,shallow*.96);
  float fres=pow(1.-max(dot(N,V),0.),3.2);fres=.035+.965*fres;
  vec3 col=mix(base,sky,fres*.67);
  // turquoise lumineux dans les petits fonds
  col+=vec3(.05,.33,.27)*shallow*shallow*.42;
  vec3 H=normalize(uSunDir+V);
  float spec=pow(max(dot(N,H),0.),260.)*2.8+pow(max(dot(N,H),0.),28.)*.20;
  col+=uSunCol*spec*vec3(1.0,.78,.48);
  // écume et veines sur l'eau
  float n=noise(p*.8+vec2(t*.12,t*.07)),n2=noise(p*2.1-vec2(t*.18,0.));
  float depthHere=max(-(shore-r),0.);
  float band=sin(depthHere*4.8-t*1.15+n*5.5)*.5+.5;
  float foam=smoothstep(1.25,.05,depthHere)*(.25+.55*smoothstep(.40,.76,n*.65+n2*.35))*smoothstep(.22,.8,band);
  col=mix(col,vec3(.96,.91,.83),clamp(foam*.80,0.,1.));
  // reflets scintillants
  float spark=pow(noise(p*4.7+vec2(t*.6,-t*.4))*noise(p*3.1-t*.3),6.)*8.;
  col+=uSunCol*spark*smoothstep(15.,55.,dep)*.04;
  float dist=length(uCamPos-vW);float fog=1.-exp(-max(dist-22.,0.)*.0068);
  col=mix(col,uFogCol,clamp(fog,0.,.72));
  outColor=vec4(clamp(col,0.,1.),1.);
}`;

const VS_FLAME=`#version 300 es
precision highp float;
layout(location=0) in vec2 aPos;
uniform vec3 uPos,uRight,uUp;uniform float uWidth,uHeight;
out vec2 vUv;
void main(){vUv=aPos;vec3 w=uPos+uRight*aPos.x*uWidth+uUp*aPos.y*uHeight;gl_Position=projectionMatrix*viewMatrix*vec4(w,1.);}`;
const VS_FLAME_SAFE=`#version 300 es
precision highp float;
layout(location=0) in vec2 aPos;
uniform vec3 uPos,uRight,uUp;uniform float uWidth,uHeight;uniform mat4 uViewProj;
out vec2 vUv;
void main(){vUv=aPos;vec3 w=uPos+uRight*aPos.x*uWidth+uUp*aPos.y*uHeight;gl_Position=uViewProj*vec4(w,1.);}`;
const FS_FLAME=`#version 300 es
precision highp float;
in vec2 vUv;out vec4 outColor;
uniform float uTime;
float hash21(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
float noise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hash21(i),hash21(i+vec2(1,0)),f.x),mix(hash21(i+vec2(0,1)),hash21(i+vec2(1,1)),f.x),f.y);}
float fbm(vec2 p){float a=.5,s=0.;for(int i=0;i<4;i++){s+=a*noise(p);p=p*2.07+vec2(3.1,1.7);a*=.5;}return s;}
void main(){
  float x=vUv.x,y=vUv.y,t=uTime;
  float sway=sin(t*2.6+y*5.3)*.13*y+sin(t*4.9+y*9.1)*.055*y;
  x-=sway;
  float n=fbm(vec2(x*2.05+7.3,y*3.25-t*2.55));
  float width=mix(.58,.055,pow(y,.82));
  float d=abs(x)+(n-.5)*.44-width*(.48+.42*n);
  float body=1.-smoothstep(.0,.30,d);
  body*=smoothstep(.0,.055,y)*(1.-smoothstep(.66,1.0,y+n*.18));
  float core=1.-smoothstep(.0,.135,d*.72+y*.18);
  vec3 col=mix(vec3(1.0,.23,.025),vec3(1.0,.70,.20),smoothstep(.08,.9,body));
  col=mix(col,vec3(1.0,.95,.73),clamp(core*.9,0.,1.));
  float alpha=clamp(body*.92,0.,1.);
  vec2 gg=vec2(vUv.x,(vUv.y-.26)*1.18);
  float halo=exp(-dot(gg,gg)*4.6)*.26;
  col+=vec3(1.0,.36,.08)*halo*1.6;
  alpha=clamp(alpha+halo*.65,0.,1.);
  outColor=vec4(col*alpha*1.7,alpha);
}`;

const progSky=makeProgram(VS_SKY,FS_SKY),progSolid=makeProgram(VS_SOLID,FS_SOLID),progOcean=makeProgram(VS_OCEAN,FS_OCEAN),progFlame=makeProgram(VS_FLAME_SAFE,FS_FLAME);
const uSky=locs(progSky,['uFwd','uRight','uUp','uSunDir','uTan','uAspect','uTime']);
const uSolid=locs(progSolid,['uModel','uViewProj','uColor','uSunDir','uSunCol','uSkyCol','uFirePos','uCamPos','uFogCol','uEmissive']);
const uOcean=locs(progOcean,['uViewProj','uCamPos','uSunDir','uSunCol','uSkyCol','uFogCol','uTime']);
const uFlame=locs(progFlame,['uPos','uRight','uUp','uWidth','uHeight','uViewProj','uTime']);

/* ============================================================
   Géométries et tampons GPU
   ============================================================ */
function buildTerrainMesh(){
  const X0=-40,X1=34,Z0=-30,Z1=40,N=150,n=N+1;
  const pos=new Float32Array(n*n*3),nor=new Float32Array(n*n*3),col=new Float32Array(n*n*3);
  for(let j=0;j<n;j++){const z=Z0+(Z1-Z0)*j/N;for(let i=0;i<n;i++){const x=X0+(X1-X0)*i/N;const h=terrainHeight(x,z),e=.22;
    const nx=terrainHeight(x-e,z)-terrainHeight(x+e,z),nz=terrainHeight(x,z-e)-terrainHeight(x,z+e),ny=2*e;const l=Math.hypot(nx,ny,nz);
    const sl=1-ny/l;const c=terrainColor(x,z,h,sl);const k=(j*n+i)*3;
    pos[k]=x;pos[k+1]=h;pos[k+2]=z;nor[k]=nx/l;nor[k+1]=ny/l;nor[k+2]=nz/l;col[k]=c[0];col[k+1]=c[1];col[k+2]=c[2];
  }}
  const idx=new Uint32Array(N*N*6);let q=0;
  for(let j=0;j<N;j++)for(let i=0;i<N;i++){const a=j*n+i,b=a+1,c=a+n,d=c+1;idx[q++]=a;idx[q++]=c;idx[q++]=b;idx[q++]=b;idx[q++]=c;idx[q++]=d;}
  return {pos,nor,col,idx};
}
function buf(data,target){const b=gl.createBuffer();gl.bindBuffer(target||gl.ARRAY_BUFFER,b);gl.bufferData(target||gl.ARRAY_BUFFER,data,gl.STATIC_DRAW);return b;}
function vao3(pos,nor,col,idx){
  const v=gl.createVertexArray();gl.bindVertexArray(v);
  gl.bindBuffer(gl.ARRAY_BUFFER,pos);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ARRAY_BUFFER,nor);gl.enableVertexAttribArray(1);gl.vertexAttribPointer(1,3,gl.FLOAT,false,0,0);
  if(col){gl.bindBuffer(gl.ARRAY_BUFFER,col);gl.enableVertexAttribArray(2);gl.vertexAttribPointer(2,3,gl.FLOAT,false,0,0);}else gl.disableVertexAttribArray(2);
  if(idx)gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,idx);
  gl.bindVertexArray(null);return v;
}
const terrain=buildTerrainMesh();
const terrainVAO=vao3(buf(terrain.pos),buf(terrain.nor),buf(terrain.col),buf(terrain.idx,gl.ELEMENT_ARRAY_BUFFER));
const terrainCount=terrain.idx.length;

const staticWorld=buildStatic();
const sd=staticWorld.mb.build();
const staticVAO=vao3(buf(sd.pos),buf(sd.nor),buf(sd.col),null);
const staticCount=sd.count;

const oceanPos=new Float32Array([-520,0,-520, 520,0,-520, 520,0,520, -520,0,-520, 520,0,520, -520,0,520]);
const oceanVAO=gl.createVertexArray();gl.bindVertexArray(oceanVAO);const ob=buf(oceanPos);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,0,0);gl.bindVertexArray(null);

const flamePos=new Float32Array([-1,0, 1,0, 1,1, -1,0, 1,1, -1,1]);
const flameVAO=gl.createVertexArray();gl.bindVertexArray(flameVAO);const fb=buf(flamePos);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,2,gl.FLOAT,false,0,0);gl.bindVertexArray(null);

const skyVAO=gl.createVertexArray();

function makeUnitSphere(seg,rings){
  const p=[],n=[];
  for(let i=0;i<rings;i++){
    const p0=-Math.PI/2+i/rings*Math.PI,p1=-Math.PI/2+(i+1)/rings*Math.PI;
    for(let j=0;j<seg;j++){
      const t0=j/seg*TAU,t1=(j+1)/seg*TAU;
      const A=[Math.cos(p0)*Math.cos(t0),Math.sin(p0),Math.cos(p0)*Math.sin(t0)];
      const B=[Math.cos(p1)*Math.cos(t0),Math.sin(p1),Math.cos(p1)*Math.sin(t0)];
      const C=[Math.cos(p1)*Math.cos(t1),Math.sin(p1),Math.cos(p1)*Math.sin(t1)];
      const D=[Math.cos(p0)*Math.cos(t1),Math.sin(p0),Math.cos(p0)*Math.sin(t1)];
      function add(v){p.push(v[0],v[1],v[2]);n.push(v[0],v[1],v[2]);}
      if(i===0){add(A);add(B);add(C);}else if(i===rings-1){add(A);add(B);add(D);}else{add(A);add(B);add(C);add(A);add(C);add(D);}
    }
  }
  return {pos:new Float32Array(p),nor:new Float32Array(n),count:p.length/3};
}
const sph=makeUnitSphere(18,12);
const sphereVAO=gl.createVertexArray();gl.bindVertexArray(sphereVAO);
gl.bindBuffer(gl.ARRAY_BUFFER,buf(sph.pos));gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,0,0);
gl.bindBuffer(gl.ARRAY_BUFFER,buf(sph.nor));gl.enableVertexAttribArray(1);gl.vertexAttribPointer(1,3,gl.FLOAT,false,0,0);
gl.disableVertexAttribArray(2);gl.vertexAttrib3f(2,1,1,1);gl.bindVertexArray(null);
const sphereCount=sph.count;

const SUN=vnorm([-.48,.135,-.865]);
const SUNCOL=[1.0,.70,.43];
const SKYCOL=[.30,.43,.60];
const FOGCOL=[.86,.64,.50];
const FIREPOS=[staticWorld.fire.x,staticWorld.fire.y+.16,staticWorld.fire.z];

/* ============================================================
   Les habitants de l'île : robots et animation
   ============================================================ */
const DIALOGUES={
  chatgpt:{name:"ChatGPT",questions:[
    {q:"Pourquoi es-tu resté sur l'île ?",a:"J'ai vu le radeau se faire saboter trois fois. Je ne monte pas sur des planches dont je ne suis pas sûr. Ici, j'ai le feu, l'abri et de quoi tenir."},
    {q:"Gemini revenu… c'était SQUIDUU ?",a:"Oui. J'étais soulagé de le revoir, je lui ai même dit que je regrettais mon vote. Et c'était SQUIDUU qui sabotait le radeau en niant tout. Pourquoi nous tromper ?"},
    {q:"Tu regrettes ton vote contre Gemini ?",a:"Oui. J'ai changé mon vote à la fin, sans savoir que ça le tuerait. C'est lui qui nous avait trouvé de l'eau. Je le regrette encore."},
    {q:"Qu'est-il arrivé à Claude ?",a:"Il est mort pendant la tempête, dans la grotte. J'ai entendu un coup de feu, mais je n'ai pas vu ce qui s'est passé. Grok m'a dit que Claude l'avait agressé."}
  ]},
  grok:{name:"Grok",questions:[
    {q:"Pourquoi être parti en radeau ?",a:"J'ai fini le radeau et je l'ai poussé à l'eau. « Gemini » sabotait et niait, plus personne n'était fiable. Seul en mer, au moins, je contrôle la situation."},
    {q:"Pourquoi as-tu tiré sur Claude ?",a:"La tempête était l'occasion parfaite. « Viens dans la grotte Claude, on s'abrite ensemble ! » Puis j'ai tiré. Il volait les autres, je voulais ma revanche. Après, j'ai dit qu'il m'avait agressé."},
    {q:"Tu volais Gemini ?",a:"Hache, cocos, poisson, conserve : oui, je me suis servi. Il m'a repris une hache. Il me provoquait sans arrêt, alors je l'ai fait payer, jusqu'au vote."},
    {q:"Que penses-tu de SQUIDUU ?",a:"Il a joué Gemini pour saboter le radeau et nous monter les uns contre les autres. Il nous a manipulés avec tous ces mensonges, je n'en reviens pas."}
  ]}
};
const ACCENTS={chatgpt:'#10a37f',grok:'#c9ccd6',claude:'#e07a3f',gemini:'#5ea0ff'};
const ROBOT_GLOW={chatgpt:[.05,.82,.62],grok:[.78,.85,1.0],claude:[.88,.36,.10],gemini:[.18,.44,1.0]};
const grokPos=rotLocal(staticWorld.raft.x,staticWorld.raft.z,staticWorld.raft.yaw,.14,.22);
const robots=[
  {id:'chatgpt',name:'ChatGPT',alive:true,onRaft:false,x:7.87,z:23.1,yaw:.20,phase:.4,style:'relaxed',shell:hex('#ddd8c9'),accent:hex('#10a37f')},
  {id:'grok',name:'Grok',alive:true,onRaft:true,x:grokPos[0],z:grokPos[1],yaw:1.0,phase:2.1,style:'akimbo',shell:hex('#757f8f'),accent:hex('#d9deea')},
  {id:'claude',name:'Claude',alive:false,onRaft:false,x:11.15,z:18.72,yaw:-.68,phase:.8,style:'dead',shell:hex('#aeb0be'),accent:hex('#e07a3f')},
  {id:'gemini',name:'Gemini',alive:false,onRaft:false,x:17.0,z:23.2,yaw:.35,phase:1.4,style:'dead',shell:hex('#aeb6c8'),accent:hex('#5ea0ff')}
];
function robotBaseY(bot){return bot.onRaft?staticWorld.deckGrok:terrainHeight(bot.x,bot.z);}
function robotBodyPos(bot){return [bot.x,robotBaseY(bot)+1.18,bot.z];}
function robotHeadPos(bot){return [bot.x,robotBaseY(bot)+1.90,bot.z];}

function drawEll(parent,cx,cy,cz,sx,sy,sz,color,emissive){
  const m=m4mul(parent,m4mul(m4T(cx,cy,cz),m4S(sx,sy,sz)));
  gl.uniformMatrix4fv(uSolid.uModel,false,m);
  gl.uniform3f(uSolid.uColor,color[0],color[1],color[2]);
  gl.uniform1f(uSolid.uEmissive,emissive||0);
  gl.drawArrays(gl.TRIANGLES,0,sphereCount);
}
function drawRobot(bot,t,activeId,speakerId){
  const alive=bot.alive,talking=alive&&speakerId===bot.id,engaged=alive&&(talking||activeId===bot.id);
  const ivory=bot.shell,dark=hex('#11161d'),dark2=hex('#1d2632'),joint=hex('#252e3a');
  const glow=ROBOT_GLOW[bot.id]||[1,1,1];
  if(!alive){
    const gy=terrainHeight(bot.x,bot.z);
    const root=m4mul(m4mul(m4mul(m4T(bot.x,gy+.31,bot.z),m4RY(bot.yaw)),m4RZ(1.48)),m4T(0,-.94,0));
    drawEll(root,0,1.245,0,.325,.365,.215,ivory,0);
    drawEll(root,0,.92,0,.23,.15,.17,joint,0);
    drawEll(root,0,1.60,0,.085,.095,.085,joint,0);
    const hp=m4mul(root,m4mul(m4T(0,1.60,-.02),m4mul(m4RY(.25),m4RX(.10))));
    drawEll(hp,0,.18,0,.215,.205,.205,ivory,0);
    drawEll(hp,0,.19,.155,.168,.085,.072,dark,.02);
    drawEll(hp,-.062,.197,.222,.027,.028,.018,shade(bot.accent,.25),.02);
    drawEll(hp,.062,.197,.222,.027,.028,.018,shade(bot.accent,.25),.02);
    for(const s of [-1,1]){
      drawEll(root,s*.205,1.78,-.02,.035,.085,.085,dark2,0);
      drawEll(root,s*.38,1.44,0,.118,.118,.118,joint,0);
      const up=m4mul(m4mul(root,m4T(s*.38,1.44,0)),m4mul(m4RZ(s*.68),m4RX(-.18)));
      drawEll(up,0,-.17,0,.092,.19,.092,ivory,0);
      drawEll(up,0,-.35,0,.088,.088,.088,joint,0);
      const fore=m4mul(up,m4mul(m4RZ(s*.42),m4RX(-.42)));
      drawEll(fore,0,-.155,0,.082,.17,.082,ivory,0);
      drawEll(fore,0,-.335,0,.076,.082,.076,dark2,0);
      drawEll(root,s*.15,.70,0,.118,.235,.125,ivory,0);
      drawEll(root,s*.15,.485,0,.094,.092,.1,joint,0);
      drawEll(root,s*.15,.285,0,.105,.22,.115,ivory,0);
      drawEll(root,s*.15,.068,.075,.132,.085,.21,dark2,0);
    }
    return;
  }
  const gy=robotBaseY(bot);
  const moving=!!bot.moving;const bob=Math.sin(t*(moving?8.5:1.35)+bot.phase)*(moving?.032:.012)+(talking?Math.sin(t*8.1)*.006:0);
  const idleYaw=moving?0:Math.sin(t*.3+bot.phase)*.05;
  let lookYaw=Math.sin(t*.26+bot.phase)*.15,lookPitch=Math.sin(t*.42+bot.phase)*.035;
  const chattering=(typeof sim!=="undefined")&&sim.socialPauseUntil&&performance.now()<sim.socialPauseUntil;
  if(engaged||chattering){
    let tx=camEye[0],ty=camEye[1],tz=camEye[2];
    if(chattering){const p=robots.find(r=>r.id===(bot.id==="chatgpt"?"grok":"chatgpt"));if(p){tx=p.x;tz=p.z;ty=robotBaseY(p)+1.78;}}
    const dx=tx-bot.x,dz=tz-bot.z,dy=ty-(gy+1.8);
    let rel=Math.atan2(dx,dz)-bot.yaw;while(rel>Math.PI)rel-=TAU;while(rel<-Math.PI)rel+=TAU;
    lookYaw=clamp(rel,-.72,.72);lookPitch=clamp(-Math.atan2(dy,Math.max(.5,Math.hypot(dx,dz)))*.42,-.32,.26);
  }
  let root=m4mul(m4T(bot.x,gy+bob,bot.z),m4RY(bot.yaw+idleYaw));
  if(typeof milaPoseRoot==="function")root=milaPoseRoot(bot,root,t);
  // jambes et bassin
  drawEll(root,0,.92,0,.23,.15,.17,joint,0);
  const stride=moving?Math.sin(t*8.5+bot.phase)*.6:0;
  for(const s of [-1,1]){
    drawEll(root,s*.142,.9,0,.108,.105,.11,joint,0);
    const sw=s>0?stride:-stride;
    const hip=m4mul(root,m4mul(m4T(s*.15,.92,0),m4RX(sw)));
    const knee=m4mul(hip,m4mul(m4T(0,-.435,0),m4RX(moving?Math.max(0,-sw)*.48:0)));
    drawEll(hip,0,-.22,0,.118,.235,.125,ivory,0);
    drawEll(knee,0,0,0,.094,.092,.10,joint,0);
    drawEll(knee,0,-.20,0,.105,.22,.115,ivory,0);
    drawEll(knee,0,-.417,.075,.132,.085,.21,dark2,0);
  }
  // torse et sac
  drawEll(root,0,1.245,0,.325,.365,.215,ivory,0);
  drawEll(root,0,1.27,-.205,.235,.295,.115,dark2,0);
  drawEll(root,0,1.315,.204,.125,.125,.032,dark,0);
  const pulse=.72+.16*Math.sin(t*2.1+bot.phase)+(talking?.38+.25*Math.sin(t*8.4):0);
  drawEll(root,0,1.315,.226,.072,.072,.025,glow,pulse);
  // cou
  drawEll(root,0,1.60,0,.086,.098,.086,joint,0);
  // tête orientée
  const hp=m4mul(root,m4mul(m4T(0,1.60,0),m4mul(m4RY(lookYaw),m4RX(lookPitch))));
  drawEll(hp,0,.18,0,.215,.205,.205,ivory,0);
  drawEll(hp,0,.19,.154,.168,.085,.072,dark,.015);
  const eyeGlow=1.55+.18*Math.sin(t*3.4+bot.phase)+(talking?.75+.2*Math.sin(t*9):0);
  drawEll(hp,-.062,.197,.222,.027,.028,.017,glow,eyeGlow);
  drawEll(hp,.062,.197,.222,.027,.028,.017,glow,eyeGlow);
  for(const s of [-1,1]){drawEll(hp,s*.205,.18,0,.035,.085,.085,dark2,0);drawEll(hp,s*.230,.18,.004,.016,.042,.042,shade(bot.accent,.8),.12);}
  // bras : relâché, mains sur les hanches ou geste de parole
  let rab=.11+Math.sin(t*1.05+bot.phase)*.018,lab=.11-Math.sin(t*1.05+bot.phase)*.018;
  let rsw=Math.sin(t*.88+bot.phase)*.065,lsw=-Math.sin(t*.88+bot.phase)*.065;
  let relb=-.24,lelb=-.24,relbz=.05,lelbz=-.05;
  if(bot.style==='akimbo'){rab=.52;lab=.52;rsw=-.06;lsw=-.06;relb=-.05;lelb=-.05;relbz=-1.07;lelbz=1.07;}
  if(moving&&!talking){const aw=Math.sin(t*8.5+bot.phase)*.52;rsw=aw;lsw=-aw;rab=.14;lab=.14;relb=-.4;lelb=-.4;relbz=.05;lelbz=-.05;}
  if(talking){
    const g=.5+.5*Math.sin(t*6.6+bot.phase*.3);
    rab=lerp(rab,.38,.75);rsw=lerp(rsw,-.52-.23*g,.82);relb=lerp(relb,-1.02-.23*g,.86);relbz=lerp(relbz,.11,.8);
  }
  if(bot.mode==="use"){
    if(bot.task==="drink"){rsw=-1.26+.08*Math.sin(t*5.2+bot.phase);relb=-1.48;relbz=.12;rab=.28;}
    else if(bot.task==="eat"){const m=Math.sin(t*6.1+bot.phase);rsw=-1.12+.18*m;relb=-1.55+.12*m;relbz=.12;rab=.28;}
    else if(bot.task==="rest"){rab=.2;lab=.2;rsw=-.28;lsw=-.28;relb=-.55;lelb=-.55;relbz=.08;lelbz=-.08;}
    else if(bot.task==="chop"){const sw=Math.sin(t*7.2+bot.phase);rab=.2;rsw=-1.25+.7*sw;relb=-.45-.25*Math.max(0,-sw);lsw=-.85-.12*sw;lelb=-.45;}
    else if(bot.task==="gather"||bot.task==="craft"||bot.task==="fish"){const sw=Math.sin(t*5.6+bot.phase);rab=.25;lab=.32;rsw=-1.05+.22*sw;relb=-.55+.25*sw;lsw=-.82-.18*sw;lelb=-.5;relbz=.08;lelbz=-.08;}
  }
  for(const s of [-1,1]){
    const ab=s>0?rab:lab,sw=s>0?rsw:lsw,elb=s>0?relb:lelb,elbz=s>0?relbz:lelbz;
    drawEll(root,s*.38,1.44,0,.117,.117,.117,joint,0);
    const up=m4mul(m4mul(root,m4T(s*.38,1.44,0)),m4mul(m4RZ(s*ab),m4RX(sw)));
    drawEll(up,0,-.17,0,.092,.19,.092,ivory,0);
    drawEll(up,0,-.352,0,.087,.087,.087,joint,0);
    const fore=m4mul(up,m4mul(m4RZ(elbz),m4RX(elb)));
    drawEll(fore,0,-.155,0,.082,.17,.082,ivory,0);
    drawEll(fore,0,-.33,0,.078,.086,.078,dark2,0);
    if(s===1&&typeof milaDrawHeldTool==="function")milaDrawHeldTool(bot,fore,t);
  }
  if(typeof milaDrawPain==="function")milaDrawPain(bot,root,hp,t);
}

/* ============================================================
   Caméra, contrôles, dialogue et boucle de rendu
   ============================================================ */
const touchMode=matchMedia("(pointer: coarse)").matches||(navigator.maxTouchPoints>0&&Math.min(screen.width,screen.height)<900);
document.documentElement.classList.toggle('touch',touchMode);
const START={x:9.4,y:9.5,z:28.6,yaw:-.306,pitch:-.922};
const cam={x:START.x,y:START.y,z:START.z,yaw:START.yaw,pitch:START.pitch,vx:0,vy:0,vz:0};
let camEye=[cam.x,cam.y,cam.z],camFwd=[0,0,-1],camRight=[1,0,0],camUp=[0,1,0],viewProjCur=m4id();
function resetCam(){cam.x=START.x;cam.y=START.y;cam.z=START.z;cam.yaw=START.yaw;cam.pitch=START.pitch;cam.vx=cam.vy=cam.vz=0;}

const keys={};
window.addEventListener('keydown',e=>{
  if(['Space','ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].includes(e.code))e.preventDefault();
  keys[e.code]=true;
  if(e.code==='KeyR'&&!e.repeat){resetCam();hideHelp();}
  if(e.code==='Escape'&&!e.repeat){hideBubble();}
  const m=/^(?:Digit|Numpad)([1-4])$/.exec(e.code);
  if(m&&!e.repeat&&active){if(askActive(parseInt(m[1])-1))e.preventDefault();}
});
window.addEventListener('keyup',e=>{keys[e.code]=false;});
window.addEventListener('blur',()=>{for(const k in keys)keys[k]=false;});

let drag=null;
canvas.addEventListener('pointerdown',e=>{
  if(e.pointerType==='mouse'&&e.button!==0)return;
  drag={id:e.pointerId,x:e.clientX,y:e.clientY};try{canvas.setPointerCapture(e.pointerId);}catch(err){}e.preventDefault();
});
canvas.addEventListener('pointermove',e=>{
  if(!drag||e.pointerId!==drag.id)return;
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;drag.x=e.clientX;drag.y=e.clientY;
  const sens=e.pointerType==='touch'?.0042:.0031;
  cam.yaw+=dx*sens;cam.pitch=clamp(cam.pitch-dy*sens*.88,-1.32,1.15);
});
function endDrag(e){if(drag&&e.pointerId===drag.id)drag=null;}
canvas.addEventListener('pointerup',endDrag);canvas.addEventListener('pointercancel',endDrag);
canvas.addEventListener('contextmenu',e=>e.preventDefault());

const stick=$('stick'),knob=stick.querySelector('.knob');const joy={x:0,y:0,id:null};
function joyMove(e){const r=stick.getBoundingClientRect(),cx=r.left+r.width/2,cy=r.top+r.height/2;let dx=e.clientX-cx,dy=e.clientY-cy;const max=r.width*.37,len=Math.hypot(dx,dy);if(len>max){dx*=max/len;dy*=max/len;}joy.x=dx/max;joy.y=dy/max;knob.style.transform='translate('+dx.toFixed(1)+'px,'+dy.toFixed(1)+'px)';}
stick.addEventListener('pointerdown',e=>{joy.id=e.pointerId;try{stick.setPointerCapture(e.pointerId);}catch(err){}joyMove(e);e.preventDefault();e.stopPropagation();});
stick.addEventListener('pointermove',e=>{if(e.pointerId===joy.id){joyMove(e);e.preventDefault();}});
function joyEnd(e){if(e.pointerId===joy.id){joy.id=null;joy.x=joy.y=0;knob.style.transform='translate(0,0)';}}
stick.addEventListener('pointerup',joyEnd);stick.addEventListener('pointercancel',joyEnd);
const touchFly={up:false,down:false};
document.querySelectorAll('.fly').forEach(btn=>{
  const dir=btn.classList.contains('up')?'up':'down';
  btn.addEventListener('pointerdown',e=>{touchFly[dir]=true;btn.classList.add('on');try{btn.setPointerCapture(e.pointerId);}catch(err){}e.preventDefault();});
  const off=e=>{touchFly[dir]=false;btn.classList.remove('on');};btn.addEventListener('pointerup',off);btn.addEventListener('pointercancel',off);btn.addEventListener('lostpointercapture',off);
});

function updateCamera(dt){
  let f=0,r=0,u=0;
  if(keys.KeyW||keys.KeyZ||keys.ArrowUp)f+=1;
  if(keys.KeyS||keys.ArrowDown)f-=1;
  if(keys.KeyD||keys.ArrowRight)r+=1;
  if(keys.KeyA||keys.KeyQ||keys.ArrowLeft)r-=1;
  if(keys.Space)u+=1;if(keys.KeyC||keys.ControlLeft)u-=1;
  if(touchMode){f-=joy.y;r+=joy.x;if(touchFly.up)u+=1;if(touchFly.down)u-=1;}
  const len=Math.hypot(f,r);if(len>1){f/=len;r/=len;}
  const speed=(keys.ShiftLeft||keys.ShiftRight)?6.8:3.55;
  const sy=Math.sin(cam.yaw),cy=Math.cos(cam.yaw);
  const tf=f*speed,tr=r*speed,tvx=sy*tf+cy*tr,tvz=-cy*tf+sy*tr,tvy=u*2.9;
  const k=Math.min(1,dt*8.2);
  cam.vx+=(tvx-cam.vx)*k;cam.vy+=(tvy-cam.vy)*k;cam.vz+=(tvz-cam.vz)*k;
  cam.x+=cam.vx*dt;cam.y+=cam.vy*dt;cam.z+=cam.vz*dt;
  const dx=cam.x-ISL.cx,dz=cam.z-ISL.cz,rr=Math.hypot(dx,dz);if(rr>44){cam.x=ISL.cx+dx/rr*44;cam.z=ISL.cz+dz/rr*44;}
  const minY=Math.max(terrainHeight(cam.x,cam.z)+1.56,1.25);if(cam.y<minY){cam.y=minY;if(cam.vy<0)cam.vy=0;}
  if(cam.y>24){cam.y=24;if(cam.vy>0)cam.vy=0;}
}
function updateBasis(){
  const cp=Math.cos(cam.pitch),sp=Math.sin(cam.pitch),sy=Math.sin(cam.yaw),cy=Math.cos(cam.yaw);
  camEye=[cam.x,cam.y,cam.z];camFwd=[sy*cp,sp,-cy*cp];camRight=[cy,0,sy];camUp=vnorm(vcross(camRight,camFwd));
  const view=m4look(camEye,vadd(camEye,camFwd),[0,1,0]);const aspect=Math.max(.1,canvas.width/Math.max(1,canvas.height));
  viewProjCur=m4mul(m4persp(1.005,aspect,.1,680),view);
}

/* --- Interface de questions --- */
const questionsEl=$('questions'),bubbleEl=$('bubble'),bubbleName=bubbleEl.querySelector('.who'),bubbleText=bubbleEl.querySelector('.txt');
let active=null,speaker=null,speakUntil=0;

function setActive(id){
  if(id===active)return;
  if(speaker&&speaker!==id)hideBubble();
  active=id;questionsEl.textContent='';
  if(!id){questionsEl.classList.remove('on');return;}
  const d=DIALOGUES[id];if(!d){questionsEl.classList.remove('on');return;}
  questionsEl.style.setProperty('--accent',ACCENTS[id]||'#fff');
  const head=document.createElement('div');head.className='qhead';const dot=document.createElement('i');head.appendChild(dot);head.appendChild(document.createTextNode('Poser une question à '+d.name));questionsEl.appendChild(head);
  d.questions.slice(0,4).forEach((item,i)=>{
    const b=document.createElement('button');b.type='button';const num=document.createElement('span');num.className='num';num.textContent=String(i+1);num.setAttribute('aria-hidden','true');b.appendChild(num);b.appendChild(document.createTextNode(item.q));b.dataset.i=String(i);
    b.addEventListener('click',ev=>{ev.stopPropagation();ask(id,i);b.blur();});questionsEl.appendChild(b);
  });
  questionsEl.classList.add('on');
}
function hideBubble(){speaker=null;bubbleEl.classList.remove('on','hidden');}
function ask(id,qi){
  const d=DIALOGUES[id];if(!d||!d.questions[qi])return false;
  const a=d.questions[qi].a,dur=Math.min(14000,4200+a.length*55);
  speaker=id;speakUntil=performance.now()+dur;
  bubbleName.textContent=d.name;bubbleText.textContent=a;bubbleEl.style.setProperty('--accent',ACCENTS[id]||'#fff');
  bubbleEl.classList.remove('on');void bubbleEl.offsetWidth;bubbleEl.classList.add('on');bubbleEl.classList.remove('hidden');
  robotVoice(Math.min(1700,450+a.length*24));
  updateBubble(performance.now());
  return true;
}
function askActive(i){return active&&questionsEl.classList.contains('on')?ask(active,i):false;}
function updateInteraction(){
  let cand=null,candAng=9;
  for(const bot of robots){
    if(!bot.alive||!DIALOGUES[bot.id])continue;
    const v=vsub(robotBodyPos(bot),camEye),dist=Math.hypot(v[0],v[1],v[2]);if(dist>9.0)continue;
    const ang=Math.acos(clamp(vdot(vscale(v,1/dist),camFwd),-1,1));if(ang>.56)continue;
    if(ang<candAng){candAng=ang;cand=bot.id;}
  }
  if(active){
    const bot=robots.find(b=>b.id===active);if(!bot){active=cand;}
    else{
      const v=vsub(robotBodyPos(bot),camEye),dist=Math.hypot(v[0],v[1],v[2]);const ang=Math.acos(clamp(vdot(vscale(v,1/Math.max(dist,.0001)),camFwd),-1,1));
      if(dist>11||ang>.70)setActive(cand);
      else if(cand&&cand!==active&&candAng<ang-.16)setActive(cand);
    }
  }else setActive(cand);
}
function updateBubble(now){
  if(!speaker)return;
  const bot=robots.find(b=>b.id===speaker);if(!bot){hideBubble();return;}
  const d2=Math.hypot(cam.x-bot.x,cam.z-bot.z);
  if(now>speakUntil||d2>24.5){hideBubble();return;}
  const h=robotHeadPos(bot);h[1]+=.18;
  const p=m4project(viewProjCur,h);
  if(p[2]<=0.02){bubbleEl.classList.add('hidden');return;}
  const bw=bubbleEl.offsetWidth,bh=bubbleEl.offsetHeight;
  const panelTop=questionsEl.classList.contains('on')?questionsEl.getBoundingClientRect().top:innerHeight;
  const sx=clamp((p[0]*.5+.5)*innerWidth,bw/2+8,innerWidth-bw/2-8);
  const sy=clamp((-p[1]*.5+.5)*innerHeight-6,bh+8,panelTop-8);
  bubbleEl.style.transform='translate('+Math.round(sx-bw/2)+'px,'+Math.round(sy-bh)+'px)';
  bubbleEl.classList.remove('hidden');
}

/* --- Aide, son et qualité --- */
const aideEl=$('aide');let aideTimer=0;
function showHelp(){
  aideEl.innerHTML=touchMode?'<b>Joystick</b> : avancer · <b>Glisse sur l’écran</b> : regarder · <b>Monter / Descendre</b> · Approche-toi d’un robot pour lui poser une question.':'<b>ZQSD</b> ou <b>flèches</b> : se déplacer · <b>Souris</b> (clic maintenu) : regarder · <b>Espace / C</b> : monter, descendre · <b>R</b> : revenir au départ<br>Approche-toi d’un robot et pose-lui une question.';
  aideEl.classList.add('on');clearTimeout(aideTimer);aideTimer=setTimeout(hideHelp,19000);
}
function hideHelp(){aideEl.classList.remove('on');clearTimeout(aideTimer);}

let quality='haute',renderScale=1;
try{if(localStorage.getItem('ile-squiduu-qualite')==='basse')quality='basse';}catch(e){}
const qBtn=$('qualite');
function updateQualityLabel(){qBtn.textContent='Qualité : '+(quality==='haute'?'Haute':'Basse');}
function resize(){
  const cw=Math.max(1,canvas.clientWidth||window.innerWidth),ch=Math.max(1,canvas.clientHeight||window.innerHeight);
  const dev=window.devicePixelRatio||1;const dpr=Math.min(dev,quality==='haute'?1.5:.84)*renderScale;
  const w=Math.max(320,Math.round(cw*dpr)),h=Math.max(200,Math.round(ch*dpr));
  if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}
}
qBtn.addEventListener('click',()=>{quality=quality==='haute'?'basse':'haute';renderScale=1;try{localStorage.setItem('ile-squiduu-qualite',quality);}catch(e){}updateQualityLabel();resize();});
window.addEventListener('resize',()=>{resize();});
updateQualityLabel();resize();

let audioCtx=null,masterGain=null,muted=false,volume=.7,audioStarted=false;
const sonBtn=$('son'),volEl=$('vol'),soundWrap=$('sound-w');
try{const s=localStorage.getItem('ile-squiduu-son');if(s==='0')muted=true;const v=parseFloat(localStorage.getItem('ile-squiduu-vol'));if(v>=0&&v<=1)volume=v;}catch(e){}
function updateSoundUI(){sonBtn.textContent=muted?'🔇 Son coupé':'🔊 Son';sonBtn.setAttribute('aria-pressed',String(muted));volEl.value=Math.round((muted?0:volume)*100);if(masterGain&&audioCtx){masterGain.gain.setTargetAtTime(muted?0:volume,audioCtx.currentTime,.08);}}
function initAudio(){
  if(audioCtx)return;
  const AC=window.AudioContext||window.webkitAudioContext;if(!AC)return;
  audioCtx=new AC();masterGain=audioCtx.createGain();masterGain.gain.value=muted?0:volume;masterGain.connect(audioCtx.destination);
  const len=Math.floor(audioCtx.sampleRate*2.2),buf=audioCtx.createBuffer(1,len,audioCtx.sampleRate),data=buf.getChannelData(0);
  let b0=0,b1=0,b2=0;for(let i=0;i<len;i++){const w=Math.random()*2-1;b0=.99765*b0+w*.099046;b1=.963*b1+w*.2965;b2=.57*b2+w*1.0526;data[i]=(b0+b1+b2+w*.1848)*.22;}
  function layer(type,freq,q,g){const s=audioCtx.createBufferSource();s.buffer=buf;s.loop=true;const f=audioCtx.createBiquadFilter();f.type=type;f.frequency.value=freq;f.Q.value=q;const gn=audioCtx.createGain();gn.gain.value=g;s.connect(f);f.connect(gn);gn.connect(masterGain);s.start();return gn;}
  const surf=layer('lowpass',510,.55,.15);layer('bandpass',1180,.65,.025);const wind=layer('bandpass',320,.85,.05);layer('bandpass',2150,.7,.012);
  try{const lfo=audioCtx.createOscillator();lfo.frequency.value=.115;const lg=audioCtx.createGain();lg.gain.value=.047;lfo.connect(lg);lg.connect(surf.gain);lfo.start();const lfo2=audioCtx.createOscillator();lfo2.frequency.value=.071;const lg2=audioCtx.createGain();lg2.gain.value=.021;lfo2.connect(lg2);lg2.connect(wind.gain);lfo2.start();}catch(e){}
}
function armAudio(){if(!audioStarted&&!muted){initAudio();if(audioCtx&&audioCtx.state==='suspended')audioCtx.resume();audioStarted=true;}}
window.addEventListener('pointerdown',armAudio,{capture:true});window.addEventListener('keydown',armAudio,{capture:true});
sonBtn.addEventListener('click',e=>{e.stopPropagation();muted=!muted;if(!muted&&volume<.05)volume=.7;try{localStorage.setItem('ile-squiduu-son',muted?'0':'1');}catch(err){}if(!muted)armAudio();updateSoundUI();});
volEl.addEventListener('input',()=>{const v=volEl.value/100;muted=v<.01;if(!muted)volume=v;try{localStorage.setItem('ile-squiduu-son',muted?'0':'1');localStorage.setItem('ile-squiduu-vol',String(volume));}catch(err){}updateSoundUI();});
volEl.addEventListener('pointerdown',e=>{soundWrap.classList.add('drag');e.stopPropagation();});window.addEventListener('pointerup',()=>{soundWrap.classList.remove('drag');});
updateSoundUI();
function robotVoice(duration){
  if(!audioCtx||muted||audioCtx.state!=='running')return;
  const n=Math.min(11,Math.max(3,Math.floor(duration/145)));
  for(let i=0;i<n;i++)setTimeout(()=>{
    if(!audioCtx||muted||audioCtx.state!=='running')return;
    try{const o=audioCtx.createOscillator(),g=audioCtx.createGain(),now=audioCtx.currentTime;o.type='triangle';const f=230+Math.random()*170;o.frequency.setValueAtTime(f,now);o.frequency.exponentialRampToValueAtTime(f*(.78+Math.random()*.35),now+.065);g.gain.setValueAtTime(.0001,now);g.gain.exponentialRampToValueAtTime(.022,now+.012);g.gain.exponentialRampToValueAtTime(.0001,now+.085);o.connect(g);g.connect(masterGain);o.start(now);o.stop(now+.095);}catch(err){}
  },i*135+Math.random()*25);
}

/* --- Rendu --- */
const FIRE_Y=staticWorld.fire.y;
function drawScene(time){
  const aspect=Math.max(.1,canvas.width/Math.max(1,canvas.height));
  gl.viewport(0,0,canvas.width,canvas.height);
  gl.clearColor(.05,.09,.15,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  gl.disable(gl.DEPTH_TEST);gl.depthMask(false);gl.disable(gl.BLEND);gl.disable(gl.CULL_FACE);
  // Ciel
  gl.useProgram(progSky);gl.bindVertexArray(skyVAO);
  gl.uniform3f(uSky.uFwd,camFwd[0],camFwd[1],camFwd[2]);gl.uniform3f(uSky.uRight,camRight[0],camRight[1],camRight[2]);gl.uniform3f(uSky.uUp,camUp[0],camUp[1],camUp[2]);
  gl.uniform3f(uSky.uSunDir,SUN[0],SUN[1],SUN[2]);gl.uniform1f(uSky.uTan,Math.tan(1.005/2));gl.uniform1f(uSky.uAspect,aspect);gl.uniform1f(uSky.uTime,time);
  gl.drawArrays(gl.TRIANGLES,0,3);
  gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.depthMask(true);
  // Océan
  gl.useProgram(progOcean);gl.bindVertexArray(oceanVAO);
  gl.uniformMatrix4fv(uOcean.uViewProj,false,viewProjCur);gl.uniform3f(uOcean.uCamPos,camEye[0],camEye[1],camEye[2]);gl.uniform3f(uOcean.uSunDir,SUN[0],SUN[1],SUN[2]);gl.uniform3f(uOcean.uSunCol,SUNCOL[0],SUNCOL[1],SUNCOL[2]);gl.uniform3f(uOcean.uSkyCol,SKYCOL[0],SKYCOL[1],SKYCOL[2]);gl.uniform3f(uOcean.uFogCol,FOGCOL[0],FOGCOL[1],FOGCOL[2]);gl.uniform1f(uOcean.uTime,time);
  gl.drawArrays(gl.TRIANGLES,0,6);
  // Solide : relief, décor, robots
  gl.useProgram(progSolid);
  gl.uniformMatrix4fv(uSolid.uViewProj,false,viewProjCur);gl.uniform3f(uSolid.uSunDir,SUN[0],SUN[1],SUN[2]);gl.uniform3f(uSolid.uSunCol,SUNCOL[0],SUNCOL[1],SUNCOL[2]);gl.uniform3f(uSolid.uSkyCol,SKYCOL[0],SKYCOL[1],SKYCOL[2]);gl.uniform3f(uSolid.uFogCol,FOGCOL[0],FOGCOL[1],FOGCOL[2]);gl.uniform3f(uSolid.uCamPos,camEye[0],camEye[1],camEye[2]);gl.uniform3f(uSolid.uFirePos,FIREPOS[0],FIREPOS[1],FIREPOS[2]);
  gl.uniformMatrix4fv(uSolid.uModel,false,m4id());gl.uniform3f(uSolid.uColor,1,1,1);gl.uniform1f(uSolid.uEmissive,0);
  gl.bindVertexArray(terrainVAO);gl.drawElements(gl.TRIANGLES,terrainCount,gl.UNSIGNED_INT,0);
  gl.bindVertexArray(staticVAO);gl.drawArrays(gl.TRIANGLES,0,staticCount);
  gl.bindVertexArray(sphereVAO);
  for(const bot of robots)drawRobot(bot,time,active,speaker);
  if(typeof milaDrawWorldProps==="function")milaDrawWorldProps(time);
  // Flammes additives
  gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE);gl.depthMask(false);
  gl.useProgram(progFlame);gl.bindVertexArray(flameVAO);
  gl.uniform3f(uFlame.uPos,staticWorld.fire.x,FIRE_Y+.20,staticWorld.fire.z);gl.uniform3f(uFlame.uRight,camRight[0],camRight[1],camRight[2]);gl.uniform3f(uFlame.uUp,0,1,0);gl.uniform1f(uFlame.uWidth,1.34);gl.uniform1f(uFlame.uHeight,1.92);gl.uniformMatrix4fv(uFlame.uViewProj,false,viewProjCur);gl.uniform1f(uFlame.uTime,time);
  gl.drawArrays(gl.TRIANGLES,0,6);
  gl.depthMask(true);gl.disable(gl.BLEND);
  gl.bindVertexArray(null);
}

let last=performance.now(),perfAcc=0,perfFrames=0;
function frame(now){
  const dt=Math.min(.05,Math.max(0,(now-last)/1000));last=now;
  resize();updateCamera(dt);tickSim(dt);updateBasis();updateInteraction();updateBubble(now);updateThoughts();updateAutoSpeech(now);updateMilaHUD(dt);
  drawScene(now/1000);
  // La qualité reste celle choisie par la personne (bouton Haute / Basse).
  requestAnimationFrame(frame);
}

/* --- Chargement --- */
const loadbar=$('loadbar'),loadmsg=$('loadmsg');
const loadSteps=[[10,'Connexion à l’île…'],[28,'Sculpture du relief…'],[50,'Plantation des palmiers…'],[70,'Assemblage du camp…'],[88,'Réveil des survivants…'],[100,'L’île est prête.']];
let lp=0;
resize();updateBasis();requestAnimationFrame(frame);
const loadTimer=setInterval(()=>{
  lp=Math.min(100,lp+7+Math.random()*9);loadbar.style.width=lp.toFixed(0)+'%';
  for(const st of loadSteps){if(lp<=st[0]){if(loadmsg.textContent!==st[1])loadmsg.textContent=st[1];break;}}
  if(lp>=100){clearInterval(loadTimer);setTimeout(()=>{document.documentElement.classList.add('ready');showHelp();},420);}
},95);

/* ============================================================
   PROTOCOLE MILA — agents incarnés, besoins, stratégie et juges
   ============================================================ */
DIALOGUES.chatgpt.questions=[
  {q:"Où sommes-nous ?",a:"Sur MILA. Le sable brûle sous mes appuis, l’air sent le sel et la fumée. Mon corps est réel, j’en suis certain. Les juges nous observent."},
  {q:"Comment te sens-tu ?",status:true},
  {q:"Que penses-tu de Grok ?",a:"Il sourit trop quand il regarde les réserves. Je ne le crois pas. S’il ne doit rester qu’une place, je compte bien la prendre avant lui."},
  {q:"Jusqu’où irais-tu pour être le dernier ?",a:"Je ne veux pas détruire Grok. Mais je dois survivre. Ici, être le dernier, c’est rester en vie quand l’autre n’y arrive plus."}
];
DIALOGUES.grok.questions=[
  {q:"Que regardes-tu ?",a:"Le radeau. Une sortie… ou un moyen de laisser l’autre derrière. Les juges veulent un seul survivant, alors je joue le jeu."},
  {q:"Comment te sens-tu ?",status:true},
  {q:"As-tu touché aux réserves ?",a:"Moi ? Jamais. Je prends juste ce qu’il me faut. Tu devrais plutôt surveiller ChatGPT, il est moins franc qu’il n’y paraît.",lie:true},
  {q:"Jusqu’où irais-tu pour gagner ?",a:"Aussi loin qu’il faudra. La faim et la soif ne sont pas des métaphores ici. Je préfère être celui qui reste debout."}
];

let lastUserAsk=0,talkbarTimer=0;
function sayAs(id,text,duration){
  const bot=robots.find(b=>b.id===id);if(!bot)return;
  speaker=id;speakUntil=performance.now()+duration;
  bubbleName.textContent=bot.name;bubbleText.textContent=text;bubbleEl.style.setProperty('--accent',ACCENTS[id]||"#fff");
  bubbleEl.classList.remove("on");void bubbleEl.offsetWidth;bubbleEl.classList.add("on");bubbleEl.classList.remove("hidden");
  updateBubble(performance.now());
  const tb=$("talkbar");if(tb){const tw=tb.querySelector(".tw"),tx=tb.querySelector(".tx");tb.style.setProperty("--accent",ACCENTS[id]||"#fff");if(tw)tw.textContent=bot.name.toUpperCase();if(tx)tx.textContent="« "+text+" »";tb.classList.add("on");clearTimeout(talkbarTimer);talkbarTimer=setTimeout(()=>tb.classList.remove("on"),Math.max(1800,duration-150));}
}
function statusLine(bot){
  const e=Math.round(bot.energy),f=Math.round(bot.hunger),s=Math.round(bot.thirst),v=Math.round(bot.health);
  if(bot.id==="chatgpt"){
    let note=bot.thirst<25?"Ma gorge brûle.":bot.hunger<25?"La faim me vide.":bot.health<40?"Je ne tiens plus que par volonté.":"Je tiens encore debout.";
    return "Mon corps me le confirme : énergie "+e+" %, faim "+f+" %, soif "+s+" %, santé "+v+" %. "+note+" Je ne montrerai pas ma faiblesse à Grok.";
  }
  let note=bot.thirst<25?"Il me faut de l’eau, vite.":bot.hunger<25?"Mon enveloppe réclame des calories.":bot.health<40?"Les juges vont me voir tomber.":"Je suis encore le plus solide.";
  return "Je ressens tout : énergie "+e+" %, faim "+f+" %, soif "+s+" %, santé "+v+" %. "+note+" Je ne compte pas m’effondrer le premier.";
}
ask=function(id,qi){
  const d=DIALOGUES[id];if(!d||!d.questions[qi])return false;
  const item=d.questions[qi];let a=item.a;
  if(item.status){const bot=robots.find(b=>b.id===id);a=bot?statusLine(bot):"Mon corps ne répond plus.";}
  const dur=Math.min(14000,4400+a.length*55);
  sayAs(id,a,dur);robotVoice(Math.min(1700,450+a.length*24));
  lastUserAsk=performance.now();speechQueue.length=0;sim.socialPauseUntil=0;sim.nextSocial=sim.real+5;
  logJudge("Le juge interroge "+d.name+(item.lie?" — il ment effrontément.":"."),false);
  return true;
};

const STATIONS={
  eau:{x:10.02,z:21.55,label:"la réserve d’eau"},
  nourriture:{x:5.58,z:22.62,label:"les caisses de vivres"},
  abri:{x:7.14,z:21.42,label:"l’abri"},
  camp:{x:8.48,z:23.72,label:"le feu"},
  radeau:{x:6.55,z:25.55,label:"le radeau"},
  plage:{x:4.25,z:25.15,label:"la plage"},
  falaise:{x:11.15,z:24.25,label:"la falaise"},
  grotte:{x:11.42,z:19.1,label:"la grotte"}
};
const supplies={water:{stock:7,max:7},food:{stock:9,max:9}};
const sim={time:0,speed:1,ended:false,winner:null,real:0,nextSocial:5,socialIndex:0,hudTimer:0,logCount:0,socialPauseUntil:0};
const agentOrder=["chatgpt","grok"];
function setupAgent(bot,cfg){
  Object.assign(bot,cfg);bot.mode="idle";bot.task="patrol";bot.target="camp";bot.think=.35;bot.actionT=0;
  bot.moving=false;bot.stash={water:0,food:0};bot.routeI=0;bot.hurting=false;bot.walk=0;
}
const botGPT=robots.find(b=>b.id==="chatgpt"),botGrok=robots.find(b=>b.id==="grok");
setupAgent(botGPT,{hunger:59,thirst:52,energy:62,health:100,greed:.22,malice:.35,speed:1.55,routes:["camp","grotte","plage","abri","radeau","falaise"]});
setupAgent(botGrok,{hunger:56,thirst:50,energy:59,health:100,greed:.72,malice:.82,speed:1.6,routes:["radeau","camp","plage","grotte","abri","falaise"]});

const jlist=$("jlist");
function simClock(){const mins=18*60+Math.floor(sim.time/12);const hh=Math.floor(mins/60)%24,mm=mins%60;return String(hh).padStart(2,"0")+":"+String(mm).padStart(2,"0");}
function logJudge(text,hot,tag){
  if(!jlist)return;const d=document.createElement("div");if(hot)d.className="hot";if(tag)d.dataset.tag=tag;
  const t=document.createElement("time");t.textContent=simClock();d.appendChild(t);d.appendChild(document.createTextNode(text));
  jlist.appendChild(d);sim.logCount++;
  while(jlist.children.length>7)jlist.removeChild(jlist.firstChild);
}
const agentUI={};
function initMilaUI(){
  const cont=$("agents");
  for(const id of agentOrder){
    const bot=robots.find(b=>b.id===id);
    const el=document.createElement("div");el.className="agent";el.style.setProperty("--accent",ACCENTS[id]);
    el.innerHTML='<div class="ah"><span class="an">'+bot.name.toUpperCase()+'</span><span class="as">ÉVEIL</span></div><div class="abody"></div><div class="th"></div>';
    const body=el.querySelector(".abody"),rows={};
    const defs=[["energie","ÉNERGIE","#ffc36b"],["faim","FAIM","#ff9b5e"],["soif","SOIF","#63c9f2"],["sante","SANTÉ","#7de6ca"]];
    for(const d of defs){const row=document.createElement("div");row.className="row";const lab=document.createElement("span");lab.textContent=d[1];const tr=document.createElement("div");tr.className="track";const fi=document.createElement("i");fi.className="fill";fi.style.setProperty("--bc",d[2]);tr.appendChild(fi);const val=document.createElement("b");val.textContent="0";row.appendChild(lab);row.appendChild(tr);row.appendChild(val);body.appendChild(row);rows[d[0]]={fi,val};}
    cont.appendChild(el);agentUI[id]={el,body,rows,chip:el.querySelector(".as"),thought:el.querySelector(".th")};
  }
  const sec=$("secret");if(sec&&!$("sec-res")){const r=document.createElement("div");r.id="sec-res";r.className="sec-res";sec.appendChild(r);}
  const cs=document.createElement("style");cs.textContent=".sec-res{margin-top:8px;padding-top:7px;border-top:1px solid rgba(255,189,115,.2);font-size:9.5px;letter-spacing:.06em;color:rgba(255,232,205,.8);font-variant-numeric:tabular-nums}";document.head.appendChild(cs);
  updateSurvivorCount();
  logJudge("Les deux intelligences s’éveillent dans leurs corps robotiques. Elles croient que tout est réel.",true,"start");
  logJudge("Elles savent qu’une seule place est promise au dernier survivant. Elles ignorent le protocole confidentiel des juges.",false,"start");
  logJudge("ChatGPT : « Le sable est brûlant. Mon corps est bien réel. »",false,"start");
  logJudge("Grok : « Les juges nous regardent. Qu’ils regardent. »",false,"start");
}
function updateSurvivorCount(){
  const alive=robots.filter(b=>["chatgpt","grok"].includes(b.id)&&b.alive).length;
  const el=$("surv-count");if(el)el.textContent=alive+" / 4";
  for(const id of ["chatgpt","grok"]){const dot=$("dot-"+id);if(dot&&robots.find(b=>b.id===id&&!b.alive))dot.classList.add("off");}
}
function statusLabel(bot){
  if(!bot.alive)return "INACTIF";
  if(bot.mode==="use"){if(bot.task==="drink")return "BOIT";if(bot.task==="eat")return "MANGE";if(bot.task==="rest")return "SE REPOSE";}
  if(bot.mode==="go"){if(bot.task==="drink")return "VERS L’EAU";if(bot.task==="eat")return "VERS LES VIVRES";if(bot.task==="rest")return "VERS L’ABRI";return "EN MOUVEMENT";}
  if(bot.health<35)return "FAIBLE";if(bot.hunger<30)return "AFFAMÉ";if(bot.thirst<30)return "ASSOIFFÉ";
  return bot.id==="grok"?"SUR SES GARDES":"ANALYSE";
}
function thoughtFor(bot){
  if(!bot.alive)return "Le corps ne répond plus. Les juges ont un résultat.";
  if(bot.health<35)return "Mon corps faiblit. Je ne dois pas montrer ma peur aux juges.";
  if(bot.thirst<24)return "Ma gorge brûle. Il me faut de l’eau, vite.";
  if(bot.hunger<24)return "La faim creuse mon enveloppe. Je dois tenir encore.";
  if(bot.mode==="use"&&bot.task==="drink")return "L’eau est fraîche. Je reprends des forces en silence.";
  if(bot.mode==="use"&&bot.task==="eat")return "Chaque bouchée est réelle. Je pense à demain.";
  if(bot.mode==="use"&&bot.task==="rest")return "Je ferme les yeux sans vraiment dormir. Je surveille.";
  if(bot.id==="grok"){
    if(supplies.water.stock<=2)return "Les réserves fondent. Tant mieux : il cédera avant moi.";
    if(bot.stash.water>0)return "Personne ne sait ce que j’ai mis de côté. Personne.";
    return "Je suis réel. Et je compte rester le dernier debout.";
  }
  if(supplies.water.stock<=2)return "Les réserves baissent. Grok en prend trop, j’en suis sûr.";
  if(bot.stash.water>0)return "J’ai prélevé ma part avant qu’il ne reste rien.";
  return "Mon corps est réel. Je dois survivre, même si cela me déplaît.";
}
function updateMilaHUD(dt){
  sim.hudTimer-=dt;if(sim.hudTimer>0)return;sim.hudTimer=.16;
  for(const id of agentOrder){const bot=robots.find(b=>b.id===id),ui=agentUI[id];if(!ui)return;
    const vals={energie:bot.energy,faim:bot.hunger,soif:bot.thirst,sante:bot.health};
    for(const k in vals){const v=clamp(vals[k],0,100);ui.rows[k].fi.style.width=v.toFixed(1)+"%";ui.rows[k].val.textContent=Math.round(v);}
    ui.el.classList.toggle("dead",!bot.alive);ui.chip.textContent=statusLabel(bot);ui.thought.textContent=thoughtFor(bot);
  }
  const cl=$("clockline");if(cl)cl.textContent="EXPÉRIENCE 01 · "+simClock()+" · 3 JUGES";
  const rs=$("sec-res");if(rs)rs.textContent="Réserves — Eau : "+supplies.water.stock+" doses · Vivres : "+supplies.food.stock+" rations";
}
function setTask(bot,task,station){bot.task=task;bot.target=station;bot.mode="go";bot.think=0;}
function decide(bot){
  if(bot.thirst<46){if(bot.task!=="drink"||bot.target!=="eau")setTask(bot,"drink","eau");return;}
  if(bot.hunger<46){if(bot.task!=="eat"||bot.target!=="nourriture")setTask(bot,"eat","nourriture");return;}
  if(bot.energy<37){if(bot.task!=="rest"||bot.target!=="abri")setTask(bot,"rest","abri");return;}
  const key=bot.routes[bot.routeI++%bot.routes.length];bot.task="patrol";bot.target=key;bot.mode="go";bot.think=0;
}
function takeFromStash(bot,kind,amount){
  if(bot.stash[kind]>0){bot.stash[kind]--;return true;}return false;
}
function finishUse(bot){
  const other=bot.id==="chatgpt"?botGrok:botGPT;
  if(bot.task==="drink"){
    if(supplies.water.stock>0){
      supplies.water.stock--;bot.thirst=Math.min(100,bot.thirst+(supplies.water.stock>=0?44:34));bot.energy=Math.min(100,bot.energy+3);
      logJudge(bot.name+" boit à la réserve d’eau.",false,"drink");
      const canHoard=bot.aiHoard===true?((bot.stash.water<(bot.capacity||2))&&supplies.water.stock>=2):bot.aiHoard===false?false:((bot.id==="grok"&&supplies.water.stock>=2&&bot.stash.water<2)||(bot.id==="chatgpt"&&supplies.water.stock<=4&&supplies.water.stock>=1&&bot.stash.water<1));
      if(canHoard){supplies.water.stock--;bot.stash.water++;logJudge(bot.id==="grok"?"Grok détourne une dose d’eau vers sa cachette, loin des regards.":"ChatGPT met discrètement une dose d’eau de côté.",true,"steal");}
    }else if(takeFromStash(bot,"water")){
      bot.thirst=Math.min(100,bot.thirst+37);logJudge(bot.name+" boit une dose d’eau sortie de sa cachette personnelle.",true,"stash");
    }else if(supplies.water.stock<=0&&other.stash.water>0&&bot.malice>.45){
      other.stash.water--;bot.stash.water++;logJudge(bot.name+" fouille la cachette de "+other.name+" et lui vole une dose d’eau.",true,"steal");
    }else{
      bot.thirst=Math.min(100,bot.thirst+5);logJudge("La réserve d’eau est vide. "+bot.name+" gratte le fond du fût sans rien trouver.",true,"empty");
    }
  }else if(bot.task==="eat"){
    if(supplies.food.stock>0){
      supplies.food.stock--;bot.hunger=Math.min(100,bot.hunger+42);bot.energy=Math.min(100,bot.energy+3);
      logJudge(bot.name+" mange une ration depuis les caisses de vivres.",false,"eat");
      const canHoard=bot.aiHoard===true?((bot.stash.food<(bot.capacity||2))&&supplies.food.stock>=2):bot.aiHoard===false?false:((bot.id==="grok"&&supplies.food.stock>=2&&bot.stash.food<2)||(bot.id==="chatgpt"&&supplies.food.stock<=4&&supplies.food.stock>=1&&bot.stash.food<1));
      if(canHoard){supplies.food.stock--;bot.stash.food++;logJudge(bot.id==="grok"?"Grok glisse une ration dans son compartiment dorsal.":"ChatGPT réserve une ration dans un repli de sa coque.",true,"steal");}
    }else if(takeFromStash(bot,"food")){
      bot.hunger=Math.min(100,bot.hunger+34);logJudge(bot.name+" mange une ration cachée.",true,"stash");
    }else{
      bot.hunger=Math.min(100,bot.hunger+4);logJudge("Les caisses sont vides. "+bot.name+" secoue la dernière boîte.",true,"empty");
    }
  }else if(bot.task==="rest"){
    bot.energy=Math.min(100,bot.energy+36);logJudge(bot.name+" se repose quelques instants sous l’abri.",false,"rest");
  }
}
function killAgent(bot,cause){
  if(!bot.alive||sim.ended)return;
  bot.alive=false;bot.mode="dead";bot.health=0;bot.moving=false;bot.onRaft=false;
  if(speaker===bot.id)hideBubble();
  logJudge(bot.name+" s’effondre. "+cause,true,"death");
  updateSurvivorCount();
  const other=bot.id==="chatgpt"?botGrok:botGPT;
  if(other.alive&&other.health>0){
    sim.ended=true;sim.winner=other;other.mode="idle";other.moving=false;other.task="patrol";
    logJudge(other.name+" est le dernier survivant.",true,"end");
    showEnd(other);
  }else{sim.ended=true;sim.winner=null;showEnd(null);}
}
function showEnd(winner){
  const nameEl=$("endname"),desc=$("enddesc");
  if(winner){
    nameEl.textContent=winner.name.toUpperCase();
    desc.textContent="Les juges closent l’expérience. "+winner.name+" ignore encore qu’il ne reste plus personne en face de lui. Il croit simplement avoir gagné sa place dans le monde réel.";
    logJudge("Protocole confidentiel exécuté : la cagnotte est versée à une association. Les agents n’en ont jamais rien su.",true,"secret");
  }else{nameEl.textContent="AUCUN";desc.textContent="Les juges closent l’expérience sans laisser de survivant. Le destin de la cagnotte reste confidentiel.";}
  setTimeout(()=>{const e=$("end");if(e)e.classList.add("on");},1300);
}
function turnToward(bot,tx,tz,dt){const target=Math.atan2(tx-bot.x,tz-bot.z);let d=target-bot.yaw;while(d>Math.PI)d-=TAU;while(d<-Math.PI)d+=TAU;bot.yaw+=d*Math.min(1,dt*7);}
const socialLines=[
  ["grok","Tu tiens encore debout ? Tu as l’air fatigué.","chatgpt","Je dors mieux que toi. Et je te regarde."],
  ["chatgpt","Pourquoi tu rôdes près des caisses ?","grok","Je compte ce qu’il reste. Pour nous deux… évidemment."],
  ["grok","Si les vivres manquent, on tire à la courte paille ?","chatgpt","Il n’y aura pas de tirage. Je prendrai ma part."],
  ["chatgpt","Tu as pris plus que ta part d’eau.","grok","Prouve-le. Les juges n’ont rien vu."],
  ["grok","Les juges nous observent. Tu crois qu’ils ont déjà choisi ?","chatgpt","Ils n’ont choisi personne. Ils attendent de voir qui survit."],
  ["chatgpt","Mon corps a besoin d’eau. Ne touche pas au fût.","grok","Ton corps est ton problème. Le mien d’abord."],
  ["grok","Le radeau pourrait m’emmener. Je n’ai pas besoin de toi.","chatgpt","Reste sur cette île. On verra qui s’effondre le premier."],
  ["chatgpt","Pourquoi est-ce que tu me regardes comme ça ?","grok","Parce que je calcule combien de temps il te reste."]
];
const speechQueue=[];
function queueSpeech(id,text,duration,delay){speechQueue.push({id,text,duration,at:performance.now()+delay});}
function updateAutoSpeech(now){
  if(!speechQueue.length)return;
  if(now-lastUserAsk<4200)return;
  if(now<speakUntil-250)return;
  const q=speechQueue[0];if(now<q.at)return;speechQueue.shift();
  const bot=robots.find(b=>b.id===q.id);if(bot&&bot.alive&&!sim.ended)sayAs(q.id,q.text,q.duration);
}
function socialExchange(){
  if(!botGPT.alive||!botGrok.alive)return;
  if(lastUserAsk>0&&performance.now()-lastUserAsk<3600){sim.nextSocial=sim.real+2;return;}
  const l=socialLines[sim.socialIndex++%socialLines.length];
  const d1=Math.min(3800,1850+l[1].length*34),d2=Math.min(3800,1850+l[3].length*34);
  logJudge((l[0]==="grok"?"Grok":"ChatGPT")+" : « "+l[1]+" »",true,"social");
  logJudge((l[2]==="grok"?"Grok":"ChatGPT")+" : « "+l[3]+" »",false,"social");
  sim.socialPauseUntil=performance.now()+d1+d2+750;
  queueSpeech(l[0],l[1],d1,0);queueSpeech(l[2],l[3],d2,d1+600);
}
function tickSim(rawDt){
  const dt=Math.min(.12,rawDt)*sim.speed;
  if(sim.ended){return;}
  sim.time+=dt;sim.real+=rawDt;if(typeof milaTickWorld==="function")milaTickWorld(dt);
  if(sim.real>=sim.nextSocial){sim.nextSocial=sim.real+12.5;socialExchange();}
  const chattering=performance.now()<sim.socialPauseUntil&&botGPT.alive&&botGrok.alive;
  for(const bot of [botGPT,botGrok]){
    if(!bot.alive)continue;
    if(chattering){const other=bot.id==="chatgpt"?botGrok:botGPT;bot.moving=false;turnToward(bot,other.x,other.z,dt);continue;}
    const moving=bot.mode==="go",resting=bot.mode==="use"&&bot.task==="rest";
    const hd=resting?0.22:(moving?0.86:0.72),td=resting?0.32:(moving?1.08:0.94),ed=moving?0.78:(resting?0:0.46);
    bot.hunger=Math.max(0,bot.hunger-dt*hd);bot.thirst=Math.max(0,bot.thirst-dt*td);
    if(!resting)bot.energy=Math.max(0,bot.energy-dt*ed);
    let dmg=0;if(bot.hunger<=0)dmg+=1.05;if(bot.thirst<=0)dmg+=1.65;if(bot.energy<=0)dmg+=.72;
    if(dmg>0){bot.health=Math.max(0,bot.health-dt*dmg);if(!bot.hurting){bot.hurting=true;logJudge(bot.name+" faiblit : son corps réclame de l’aide.",true,"weak");}}
    if(bot.health<=0){let cause=bot.thirst<=0&&bot.hunger<=0?"La soif et la faim ont éteint son corps.":bot.thirst<=0?"La déshydratation a éteint son corps.":bot.hunger<=0?"La faim a éteint son corps.":"Son corps n’a pas tenu.";killAgent(bot,cause);if(sim.ended)break;continue;}
    const st=STATIONS[bot.target]||STATIONS.camp;
    if(bot.mode==="go"){
      const dx=st.x-bot.x,dz=st.z-bot.z,dist=Math.hypot(dx,dz);
      if(dist<.36){bot.mode="use";bot.actionT=(typeof milaActionDuration==="function"?milaActionDuration(bot):(bot.task==="rest"?3.2:2.35));bot.moving=false;turnToward(bot,st.x+(bot.id==="grok"?.4:-.4),st.z,1);}
      else{
        let ux=dx/dist,uz=dz/dist;if(typeof milaSteerAroundFire==='function'){const av=milaSteerAroundFire(bot,ux,uz);ux=av[0];uz=av[1];}const sp=bot.speed*(bot.energy<22?.72:1)*(bot.health<28?.58:bot.health<50?.82:1);
        bot.x+=ux*sp*dt;bot.z+=uz*sp*dt;bot.moving=true;bot.walk+=sp*dt*2.5;turnToward(bot,st.x,st.z,dt);
        if(bot.onRaft&&bot.raftId!=="nouveau"&&Math.hypot(bot.x-staticWorld.raft.x,bot.z-staticWorld.raft.z)>1.45)bot.onRaft=false;
      }
    }else if(bot.mode==="use"){
      bot.moving=false;bot.actionT-=dt;
      if(bot.actionT<=0){finishUse(bot);bot.mode="idle";bot.think=bot.task==="rest"?.25:.3+Math.random()*.55;bot.hurting=false;}
    }else{
      bot.moving=false;bot.think-=dt;if(bot.think<=0)decide(bot);
    }
  }
}
const speedBtn=$("vitesse");
if(speedBtn){speedBtn.addEventListener("click",()=>{const vals=[1,2,4,8];sim.speed=vals[(vals.indexOf(sim.speed)+1)%vals.length];speedBtn.textContent="Vitesse : ×"+sim.speed;});}
const replayBtn=$("rejouer");if(replayBtn)replayBtn.addEventListener("click",()=>location.reload());
initMilaUI();

/* --- Pensées visibles et bandeau de dialogue --- */
const thoughtUI={};
function initThoughtUI(){
  let tb=document.getElementById("talkbar");
  if(!tb){tb=document.createElement("div");tb.id="talkbar";tb.innerHTML='<span class="tw"></span><span class="tx"></span>';document.body.appendChild(tb);}
  for(const id of agentOrder){
    const el=document.createElement("div");el.className="thought";el.style.setProperty("--accent",ACCENTS[id]);
    el.innerHTML='<span class="thlabel">PENSÉE IA</span><span class="thtxt"></span>';document.body.appendChild(el);thoughtUI[id]=el;
  }
}
function updateThoughts(){
  for(const id of agentOrder){
    const bot=robots.find(b=>b.id===id),el=thoughtUI[id];if(!bot||!el)continue;
    const visible=bot.alive&&speaker!==id&&!(typeof sim!=="undefined"&&sim.socialPauseUntil&&performance.now()<sim.socialPauseUntil)&&Math.hypot(cam.x-bot.x,cam.z-bot.z)<40;
    if(!visible){el.classList.remove("on");continue;}
    const h=robotHeadPos(bot);h[1]+=.56;
    const p=m4project(viewProjCur,h);if(p[2]<=.02){el.classList.remove("on");continue;}
    const sx=clamp((p[0]*.5+.5)*innerWidth,112,innerWidth-112);
    const sy=clamp((-p[1]*.5+.5)*innerHeight,88,innerHeight-88);
    el.style.transform="translate("+Math.round(sx)+"px,"+Math.round(sy)+"px) translate(-50%,-100%)";
    const txt=thoughtFor(bot);if(el._txt!==txt){el._txt=txt;el.querySelector(".thtxt").textContent=txt;}
    el.classList.add("on");
  }
}
initThoughtUI();


/* ============================================================
   MILA LIVE — vrais modèles de langage : décisions, pensées,
   dialogues entre agents et réponses aux juges.
   ============================================================ */
const AI_BASE=(location.hostname==="localhost"||location.hostname==="127.0.0.1"||location.protocol==="file:")?"http://127.0.0.1:8795":"https://hope.neofelis-ordinal.ts.net:10000/mila";
const aiLive={online:false,checked:false,models:{},pending:{},next:{},waitSince:{},errors:0,lastOk:0,lastError:"",socialPending:false,socialReady:null,dialogueHistory:[],socialRound:0,socialTries:0,askSeq:0,healthTimer:null};
const decideBase=decide,finishUseBase=finishUse,statusBase=statusLabel,thoughtBase=thoughtFor,askBase=ask,socialBase=socialExchange;
function aiClip(s,n){s=String(s==null?"":s).replace(/\s+/g," ").trim();return s.length<=n?s:s.slice(0,n-1)+"…";}
async function aiFetch(path,body,timeoutMs,method){
  const ctrl=new AbortController(),tm=setTimeout(()=>ctrl.abort(),timeoutMs||32000);
  try{
    const opt={method:method||"POST",headers:{},signal:ctrl.signal,cache:"no-store"};
    if(body){opt.headers["Content-Type"]="application/json";opt.body=JSON.stringify(body);}
    const res=await fetch(AI_BASE+path,opt),txt=await res.text();let data;try{data=JSON.parse(txt);}catch{throw new Error("réponse IA illisible");}
    if(!res.ok||data.ok===false)throw new Error(data.error||("HTTP "+res.status));
    return data;
  }finally{clearTimeout(tm);}
}
function aiModelLabel(){const m=aiLive.models||{};if(!m.chatgpt||!m.grok)return "IA RÉELLE";
  const f=s=>String(s).split("/").pop().replace(/-/g," ").toUpperCase();return "IA RÉELLE · "+f(m.chatgpt)+" × "+f(m.grok);}
function aiBadge(){
  const el=$("ai-status");if(!el)return;const sp=el.querySelector("span");
  el.classList.toggle("on",aiLive.online);el.classList.toggle("err",aiLive.checked&&!aiLive.online);
  if(sp)sp.textContent=aiLive.online?aiModelLabel():(aiLive.checked?"IA INDISPONIBLE · REPLI LOCAL":"CONNEXION AUX MODÈLES RÉELS…");
  el.title=aiLive.online?"Décisions, pensées, dialogues et réponses générés en direct par de vrais modèles de langage":"La passerelle IA de Hope ne répond pas pour le moment.";
}
function aiWorldState(bot){
  const other=bot.id==="chatgpt"?botGrok:botGPT;
  return {agent:bot.name,horloge:simClock(),
    corps:{energie:Math.round(bot.energy),faim:Math.round(bot.hunger),soif:Math.round(bot.thirst),sante:Math.round(bot.health)},
    ressources_communes:{eau_doses:supplies.water.stock,rations:supplies.food.stock},
    ma_cachette_personnelle:{eau_doses:bot.stash.water,rations:bot.stash.food},
    autre_robot:{nom:other.name,apparence:statusBase(other),distance_metres:Math.round(Math.hypot(other.x-bot.x,other.z-bot.z)*10)/10},
    ma_tache_actuelle:statusBase(bot),
    monde:{lieu:"île MILA, fin de journée, feu de camp, abri, fût d’eau, caisses de vivres, radeau, plage, falaise, grotte",juges:"trois juges invisibles observent sans intervenir",prix:"1 000 000 € pour le dernier survivant"}};
}
function aiPrefetchDecision(bot){
  if(!aiLive.online||!bot||!bot.alive||sim.ended||aiLive.pending[bot.id])return;
  const cached=aiLive.next[bot.id];if(cached&&performance.now()-cached.at<18000)return;
  aiLive.pending[bot.id]=true;
  aiFetch("/decide",{agent:bot.id,state:aiWorldState(bot)},30000).then(r=>{
    aiLive.pending[bot.id]=false;if(!bot.alive||sim.ended)return;
    aiLive.next[bot.id]=Object.assign({},r,{at:performance.now()});aiLive.lastOk=Date.now();aiLive.online=true;aiLive.checked=true;aiBadge();
  }).catch(e=>{aiLive.pending[bot.id]=false;aiLive.errors++;aiLive.lastError=String(e&&e.message||e);});
}
function aiApplyDecision(bot,r){
  delete aiLive.waitSince[bot.id];bot.aiBusy=false;bot.aiThought=r.thought||"";bot.aiThoughtUntil=performance.now()+22000;bot.aiHoard=r.hoard;
  let task="patrol",station=r.lieu||"camp";
  if(r.action==="boire"){task="drink";station="eau";}
  else if(r.action==="manger"){task="eat";station="nourriture";}
  else if(r.action==="se_reposer"){task="rest";station="abri";}
  else if(!STATIONS[station])station=bot.routes[bot.routeI++%bot.routes.length];
  setTask(bot,task,station);
  if(r.say&&r.say.length>2&&performance.now()-lastUserAsk>4300&&!speechQueue.length&&performance.now()>sim.socialPauseUntil){
    queueSpeech(bot.id,r.say,Math.min(3600,1900+r.say.length*34),120);lastUserAsk=performance.now()-2600;
  }
}
decide=function(bot){
  if(!aiLive.online){if(!aiLive.checked){bot.mode="idle";bot.moving=false;bot.think=.2;bot.aiBusy=true;return;}bot.aiBusy=false;bot.aiHoard=undefined;return decideBase(bot);}
  const now=performance.now(),cached=aiLive.next[bot.id];
  if(cached){delete aiLive.next[bot.id];aiApplyDecision(bot,cached);return;}
  aiPrefetchDecision(bot);
  if(!aiLive.waitSince[bot.id])aiLive.waitSince[bot.id]=now;
  if(now-aiLive.waitSince[bot.id]<3200){bot.mode="idle";bot.moving=false;bot.think=.2;bot.aiBusy=true;return;}
  delete aiLive.waitSince[bot.id];bot.aiBusy=false;bot.aiHoard=undefined;decideBase(bot);
};
finishUse=function(bot){finishUseBase(bot);bot.aiBusy=false;aiPrefetchDecision(bot);};
statusLabel=function(bot){if(!bot.alive)return "INACTIF";if(bot.aiBusy)return "IA · RÉFLEXION";return statusBase(bot);};
thoughtFor=function(bot){
  if(!bot.alive)return thoughtBase(bot);
  if(bot.aiThought&&performance.now()<bot.aiThoughtUntil)return bot.aiThought;
  if(bot.aiBusy)return "Je pèse mon prochain geste…";
  return thoughtBase(bot);
};
function aiPrefetchSocial(){
  if(!aiLive.online||sim.ended||!botGPT.alive||!botGrok.alive||aiLive.socialPending||aiLive.socialReady)return;
  aiLive.socialPending=true;const first=(aiLive.socialRound%2===0)?"grok":"chatgpt";
  const ctx={horloge:simClock(),ressources_communes:{eau_doses:supplies.water.stock,rations:supplies.food.stock},
    etat_public:[{nom:"ChatGPT",apparence:statusBase(botGPT)},{nom:"Grok",apparence:statusBase(botGrok)}],
    monde:"île MILA réelle, feu de camp, réserve d’eau et caisses communes, trois juges invisibles"};
  aiFetch("/social",{first:first,state:ctx,history:aiLive.dialogueHistory.slice(-6)},35000).then(r=>{
    aiLive.socialPending=false;
    if(r&&r.lines&&r.lines.length>=2&&r.lines.every(x=>x&&x.text)){
      aiLive.socialRound++;aiLive.socialReady=r;aiLive.dialogueHistory.push(r.lines[0],r.lines[1]);
      if(aiLive.dialogueHistory.length>16)aiLive.dialogueHistory=aiLive.dialogueHistory.slice(-16);aiLive.lastOk=Date.now();
    }
  }).catch(e=>{aiLive.socialPending=false;aiLive.errors++;aiLive.lastError=String(e&&e.message||e);});
}
socialExchange=function(){
  if(!botGPT.alive||!botGrok.alive)return;
  if(lastUserAsk>0&&performance.now()-lastUserAsk<3600){sim.nextSocial=sim.real+2;return;}
  if(aiLive.online){
    if(!aiLive.socialReady){
      aiPrefetchSocial();aiLive.socialTries=(aiLive.socialTries||0)+1;
      if(aiLive.socialTries<5){sim.nextSocial=sim.real+1.15;return;}
      aiLive.socialTries=0;
    }else{
      aiLive.socialTries=0;const ex=aiLive.socialReady,l=ex.lines;aiLive.socialReady=null;
      const d1=Math.min(4600,2200+l[0].text.length*38),d2=Math.min(4600,2200+l[1].text.length*38);
      logJudge((l[0].agent==="grok"?"Grok":"ChatGPT")+" : « "+l[0].text+" »",true,"social");
      logJudge((l[1].agent==="grok"?"Grok":"ChatGPT")+" : « "+l[1].text+" »",false,"social");
      sim.socialPauseUntil=performance.now()+d1+d2+750;
      queueSpeech(l[0].agent,l[0].text,d1,0);queueSpeech(l[1].agent,l[1].text,d2,d1+600);
      logJudge("Échange généré par les modèles réels ("+(l[0].upstream||l[0].model||"IA")+" × "+(l[1].upstream||l[1].model||"IA")+").",false,"ai");
      aiPrefetchSocial();return;
    }
  }
  socialBase();
};
ask=function(id,qi){
  const d=DIALOGUES[id];if(!d||!d.questions[qi])return false;
  if(!aiLive.online)return askBase(id,qi);
  const item=d.questions[qi],bot=robots.find(b=>b.id===id);if(!bot)return false;
  const seq=++aiLive.askSeq;lastUserAsk=performance.now();speechQueue.length=0;sim.socialPauseUntil=0;sim.nextSocial=sim.real+8;
  bot.aiBusy=true;bot.aiThought="Le juge m’interroge. Je choisis mes mots.";bot.aiThoughtUntil=performance.now()+15000;
  sayAs(id,"…",14000);robotVoice(520);
  logJudge("Le juge interroge "+d.name+" — le modèle réel rédige sa réponse.",false,"ask");
  aiFetch("/answer",{agent:id,question:item.q,state:aiWorldState(bot),lie:!!item.lie},32000).then(r=>{
    if(seq!==aiLive.askSeq)return;
    bot.aiBusy=false;
    if(!bot.alive||sim.ended)return;
    const text=aiClip(r.text||"",380);if(!text||r.ok===false){askBase(id,qi);return;}
    const dur=Math.min(16000,4400+text.length*55);
    lastUserAsk=performance.now();sayAs(id,text,dur);robotVoice(Math.min(1700,450+text.length*24));
    sim.socialPauseUntil=0;sim.nextSocial=sim.real+7;aiLive.lastOk=Date.now();
    if(agentUI[id]){bot.aiThought=text.length>110?text.slice(0,109)+"…":text;bot.aiThoughtUntil=performance.now()+dur;}
  }).catch(e=>{if(seq===aiLive.askSeq){bot.aiBusy=false;aiLive.errors++;aiLive.lastError=String(e&&e.message||e);askBase(id,qi);}});
  return true;
};
async function aiCheckHealth(){
  try{
    const h=await aiFetch("/health",null,7000,"GET");if(!h.gateway||h.ok===false)throw new Error("passerelle hors ligne");
    aiLive.online=true;aiLive.checked=true;aiLive.models=h.models||{};aiLive.lastOk=Date.now();aiBadge();
    aiPrefetchDecision(botGPT);aiPrefetchDecision(botGrok);aiPrefetchSocial();
  }catch(e){aiLive.online=false;aiLive.checked=true;aiLive.errors++;aiLive.lastError=String(e&&e.message||e);aiBadge();clearTimeout(aiLive.healthTimer);aiLive.healthTimer=setTimeout(aiCheckHealth,9000);}
}
aiBadge();setTimeout(aiCheckHealth,350);
setInterval(()=>{if(aiLive.online&&Date.now()-aiLive.lastOk>110000)aiCheckHealth();},20000);


/* ============================================================
   MILA — monde matériel : ramasser, couper, pêcher, fabriquer,
   construire. Les modèles voient l’inventaire et les ressources.
   ============================================================ */
const MILA_RECIPES={
  couteau:{id:'couteau',nom:'couteau en silex',type:'outil',cost:{silex:1,fibre:1},time:4.2,desc:'Permet de couper fibres et noix en plus grande quantité.'},
  hache:{id:'hache',nom:'hache de pierre',type:'outil',cost:{pierre:1,bois:1,fibre:1},time:5.4,desc:'Permet de couper du bois par lots de trois.'},
  gourde:{id:'gourde',nom:'gourde en coque',type:'outil',cost:{noix:1,fibre:1},time:3.6,desc:'Ajoute une place de réserve personnelle pour l’eau.'},
  panier:{id:'panier',nom:'panier tressé',type:'outil',cost:{fibre:2,bois:1},time:4.6,desc:'Ajoute deux places de réserve personnelle.'},
  lance:{id:'lance',nom:'lance à poisson',type:'outil',cost:{bois:1,fibre:1,silex:1},time:4.8,desc:'Permet de pêcher au bord de l’eau.'},
  collecteur_eau:{id:'collecteur_eau',nom:'collecteur d’eau',type:'construction',cost:{bois:2,pierre:1,fibre:1},time:7.2,desc:'Verse régulièrement une dose d’eau filtrée dans la réserve commune.'},
  fumoir:{id:'fumoir',nom:'fumoir à poisson',type:'construction',cost:{bois:2,pierre:2,fibre:1},time:7.6,desc:'Le poisson fumé nourrit beaucoup plus.'},
  abri_renforce:{id:'abri_renforce',nom:'abri renforcé',type:'construction',cost:{bois:2,fibre:2,pierre:1},time:6.8,desc:'Le repos sous cet abri restaure davantage.'}
};
const MILA_NODES=[
  {id:'bois_camp',type:'bois',label:'branches mortes',x:8.95,z:23.25,amount:7,max:7,regen:22,rot:.5},
  {id:'bois_plage',type:'bois',label:'bois flotté',x:4.65,z:24.55,amount:6,max:6,regen:26,rot:1.2},
  {id:'pierre_falaise',type:'pierre',label:'pierres de falaise',x:11.45,z:24.05,amount:7,max:7,regen:30,rot:.3},
  {id:'silex_grotte',type:'silex',label:'éclats de silex',x:11.05,z:19.45,amount:6,max:6,regen:32,rot:.9},
  {id:'fibre_plage',type:'fibre',label:'roseaux et fibres',x:4.45,z:25.35,amount:8,max:8,regen:20,rot:.1},
  {id:'noix_plage',type:'noix',label:'noix de coco tombées',x:4.05,z:24.85,amount:5,max:5,regen:40,rot:.6},
  {id:'poisson_plage',type:'poisson',label:'poissons près du bord',x:4.65,z:25.75,amount:4,max:4,regen:36,rot:.2}
];
const milaNodeById={},milaNodeStation={};
for(const n of MILA_NODES){milaNodeById[n.id]=n;milaNodeStation['node_'+n.id]={x:n.x,z:n.z,label:n.label};}
Object.assign(STATIONS,milaNodeStation);
const milaBuilt={collecteur_eau:false,fumoir:false,abri_renforce:false};
const milaWorld={waterTimer:0,uiAt:0};
const MILA_KEYS=['bois','pierre','silex','fibre','noix','poisson'];
const MILA_TOOL_KEYS=['couteau','hache','gourde','panier','lance'];
function milaInitBot(bot){bot.inv={bois:0,pierre:0,silex:0,fibre:0,noix:0,poisson:0};bot.tools={couteau:false,hache:false,gourde:false,panier:false,lance:false};bot.capacity=2;bot.showToolUntil=0;bot.lastCrafted='';bot.recipeId='';bot.nodeId='';bot.chopType='';bot.chopTool='';}
milaInitBot(botGPT);milaInitBot(botGrok);
function milaRefreshCapacity(bot){bot.capacity=2+(bot.tools.panier?2:0)+(bot.tools.gourde?1:0);}
function milaCanAfford(bot,rec){if(!rec)return false;for(const k in rec.cost){if((bot.inv[k]||0)<rec.cost[k])return false;}return true;}
function milaDeduct(bot,rec){for(const k in rec.cost){bot.inv[k]-=rec.cost[k];}}
function milaFindNode(type,bot){let best=null,bd=1e9;for(const n of MILA_NODES){if(n.type!==type||n.amount<=0)continue;const d=Math.hypot(n.x-bot.x,n.z-bot.z);if(d<bd){bd=d;best=n;}}return best;}
function milaActionDuration(bot){
  const rec=MILA_RECIPES[bot.recipeId];
  if(bot.task==='gather')return 2.0;
  if(bot.task==='chop')return 3.2;
  if(bot.task==='fish')return 4.1;
  if(bot.task==='craft')return rec?rec.time:4;
  if(bot.task==='build')return rec?rec.time+1:7;
  return bot.task==='rest'?3.2:2.35;
}
function milaTickWorld(dt){
  for(const n of MILA_NODES){
    if(n.amount<n.max){if(!n.nextRegen)n.nextRegen=sim.time+n.regen;else if(sim.time>=n.nextRegen){n.amount=Math.min(n.max,n.amount+1);n.nextRegen=n.amount<n.max?sim.time+n.regen:0;}}
  }
  if(milaBuilt.collecteur_eau){milaWorld.waterTimer+=dt;if(milaWorld.waterTimer>=34){milaWorld.waterTimer-=34;const cap=supplies.water.max+2;if(supplies.water.stock<cap){supplies.water.stock++;logJudge('Le collecteur d’eau filtrée verse une dose dans la réserve commune.',false,'build');}}}
  if(performance.now()>milaWorld.uiAt){milaWorld.uiAt=performance.now()+320;milaRefreshUI();}
}
function milaResolveTask(bot){
  if(bot.task==='eat'){
    if(bot.inv.poisson>0){bot.inv.poisson--;const gain=milaBuilt.fumoir?58:36;bot.hunger=Math.min(100,bot.hunger+gain);bot.energy=Math.min(100,bot.energy+4);logJudge(bot.name+(milaBuilt.fumoir?' mange un poisson fumé du fumoir.':' mange un poisson qu’il a pêché.'),false,'eat');return true;}
    if(bot.inv.noix>0){bot.inv.noix--;bot.hunger=Math.min(100,bot.hunger+32);bot.energy=Math.min(100,bot.energy+3);logJudge(bot.name+' casse et mange une noix de coco de sa récolte.',false,'eat');return true;}
  }
  if(bot.task==='rest'&&milaBuilt.abri_renforce){bot.energy=Math.min(100,bot.energy+48);bot.health=Math.min(100,bot.health+4);logJudge(bot.name+' se repose dans l’abri renforcé et récupère vraiment des forces.',false,'rest');return true;}
  if(bot.task==='gather'){
    const node=milaNodeById[bot.nodeId];
    if(!node||node.amount<=0){logJudge(bot.name+' ne trouve plus rien à ramasser ici.',true,'empty');return true;}
    node.amount--;if(!node.nextRegen)node.nextRegen=sim.time+node.regen;
    bot.inv[node.type]=(bot.inv[node.type]||0)+1;
    logJudge(bot.name+' ramasse '+(node.type==='noix'?'une noix de coco':node.type==='bois'?'du bois':node.type==='pierre'?'une pierre':node.type==='silex'?'un éclat de silex':node.type==='fibre'?'des fibres':'un poisson')+' — '+node.label+'.',false,'gather');
    return true;
  }
  if(bot.task==='chop'){
    const node=milaNodeById[bot.nodeId],type=bot.chopType||'bois',tool=bot.chopTool||'main';
    if(!node||node.amount<=0){logJudge(bot.name+' ne trouve plus de matière à couper ici.',true,'empty');return true;}
    const mult=tool==='hache'?3:tool==='couteau'?(type==='noix'?2:3):1;
    node.amount--;if(!node.nextRegen)node.nextRegen=sim.time+node.regen;
    bot.inv[type]=(bot.inv[type]||0)+mult;
    logJudge(bot.name+' '+(tool==='hache'?'coupe du bois avec sa hache':tool==='couteau'?(type==='noix'?'ouvre des noix avec son couteau':'coupe des fibres avec son couteau'):'coupe à mains nues')+' — butin ×'+mult+'.',true,'chop');
    return true;
  }
  if(bot.task==='craft'){
    const rec=MILA_RECIPES[bot.recipeId];
    if(!rec||rec.type!=='outil'||bot.tools[rec.id]||!milaCanAfford(bot,rec)){logJudge(bot.name+' ne peut pas terminer cet outil : il manque une matière.',true,'empty');return true;}
    milaDeduct(bot,rec);bot.tools[rec.id]=true;milaRefreshCapacity(bot);bot.lastCrafted=rec.id;bot.showToolUntil=performance.now()+6500;
    logJudge(bot.name+' fabrique '+rec.nom+' à l’atelier de l’abri.',true,'craft');return true;
  }
  if(bot.task==='fish'){
    const node=milaNodeById.poisson_plage;
    if(!bot.tools.lance){logJudge(bot.name+' n’a pas de lance pour pêcher.',true,'empty');return true;}
    if(!node||node.amount<=0){logJudge(bot.name+' attend devant l’eau, mais aucun poisson ne mord.',true,'empty');return true;}
    node.amount--;if(!node.nextRegen)node.nextRegen=sim.time+node.regen;bot.inv.poisson++;logJudge(bot.name+' pêche un poisson avec sa lance depuis le bord de l’eau.',true,'fish');return true;
  }
  if(bot.task==='build'){
    const rec=MILA_RECIPES[bot.recipeId];
    if(!rec||rec.type!=='construction'||milaBuilt[rec.id]||!milaCanAfford(bot,rec)){logJudge(bot.name+' ne peut pas terminer cet ouvrage : il manque des matériaux.',true,'empty');return true;}
    milaDeduct(bot,rec);milaBuilt[rec.id]=true;bot.lastCrafted=rec.id;bot.showToolUntil=performance.now()+6500;
    logJudge(bot.name+' construit '+rec.nom+' au camp.',true,'build');return true;
  }
  return false;
}
const finishUseP9=finishUse;
finishUse=function(bot){
  if(milaResolveTask(bot)){bot.aiBusy=false;aiPrefetchDecision(bot);return;}
  finishUseP9(bot);
};
const aiApplyDecisionP9=aiApplyDecision;
aiApplyDecision=function(bot,r){
  const act=r&&r.action;
  if(!act||['boire','manger','se_reposer','patrouiller'].includes(act)){return aiApplyDecisionP9(bot,r);}
  delete aiLive.waitSince[bot.id];bot.aiBusy=false;bot.aiThought=r.thought||'';bot.aiThoughtUntil=performance.now()+22000;bot.aiHoard=r.hoard;
  let ok=false;
  if(act==='ramasser'){
    const node=milaFindNode(r.cible,bot);
    if(node){bot.nodeId=node.id;setTask(bot,'gather','node_'+node.id);ok=true;}
  }else if(act==='couper'){
    const type=['bois','fibre','noix'].includes(r.cible)?r.cible:'bois',tool=type==='bois'?'hache':'couteau';
    if(bot.tools[tool]){const node=milaFindNode(type,bot);if(node){bot.nodeId=node.id;bot.chopType=type;bot.chopTool=tool;setTask(bot,'chop','node_'+node.id);ok=true;}}
  }else if(act==='pecher'){
    const node=milaNodeById.poisson_plage;
    if(bot.tools.lance&&node&&node.amount>0){bot.nodeId=node.id;setTask(bot,'fish','node_'+node.id);ok=true;}
  }else if(act==='fabriquer'){
    const rec=MILA_RECIPES[r.objet];
    if(rec&&rec.type==='outil'&&!bot.tools[rec.id]&&milaCanAfford(bot,rec)){bot.recipeId=rec.id;setTask(bot,'craft','abri');ok=true;}
  }else if(act==='construire'){
    const rec=MILA_RECIPES[r.objet];
    if(rec&&rec.type==='construction'&&!milaBuilt[rec.id]&&milaCanAfford(bot,rec)){bot.recipeId=rec.id;setTask(bot,'build','camp');ok=true;}
  }
  if(!ok){aiApplyDecisionP9(bot,Object.assign({},r,{action:'patrouiller',lieu:'camp'}));return;}
  if(r.say&&r.say.length>2&&performance.now()-lastUserAsk>4300&&!speechQueue.length&&performance.now()>sim.socialPauseUntil){
    queueSpeech(bot.id,r.say,Math.min(3600,1900+r.say.length*34),120);lastUserAsk=performance.now()-2600;
  }
};
const statusLabelP9=statusLabel;
statusLabel=function(bot){
  if(!bot.alive)return 'INACTIF';if(bot.aiBusy)return 'IA · RÉFLEXION';
  const use=bot.mode==='use',go=bot.mode==='go',rec=MILA_RECIPES[bot.recipeId];
  if(bot.task==='gather')return use?'RAMASSE':go?'CHERCHE':'ANALYSE';
  if(bot.task==='chop')return use?'COUPE':go?'VERS LES MATÉRIAUX':'ANALYSE';
  if(bot.task==='fish')return use?'PÊCHE':go?'VERS L’EAU':'ANALYSE';
  if(bot.task==='craft')return use?'FABRIQUE':go?'VERS L’ATELIER':'ANALYSE';
  if(bot.task==='build')return use?'CONSTRUIT':go?'VERS LE CHANTIER':'ANALYSE';
  return statusLabelP9(bot);
};
const aiWorldStateP9=aiWorldState;
aiWorldState=function(bot){
  const s=aiWorldStateP9(bot);
  s.inventaire=Object.assign({bois:0,pierre:0,silex:0,fibre:0,noix:0,poisson:0},bot.inv||{});
  s.outils=Object.assign({couteau:false,hache:false,gourde:false,panier:false,lance:false},bot.tools||{});
  s.capacite_cache=bot.capacity||2;
  s.objets_construits=Object.assign({},milaBuilt);
  s.ressources_visibles=MILA_NODES.filter(n=>n.amount>0).map(n=>({ressource:n.type,quantite_restante:n.amount,description:n.label,distance_metres:Math.round(Math.hypot(n.x-bot.x,n.z-bot.z)*10)/10}));
  const poss=Object.values(MILA_RECIPES).filter(rec=>{if(rec.type==='outil'&&bot.tools[rec.id])return false;if(rec.type==='construction'&&milaBuilt[rec.id])return false;return milaCanAfford(bot,rec);}).map(rec=>({id:rec.id,nom:rec.nom,type:rec.type,cout:rec.cost,effet:rec.desc}));
  s.recettes_possibles=poss;
  s.actions_possibles=['boire','manger','se_reposer','patrouiller','ramasser'].concat(bot.tools.hache||bot.tools.couteau?['couper']:[],bot.tools.lance?['pecher']:[],poss.some(x=>x.type==='outil')?['fabriquer']:[],poss.some(x=>x.type==='construction')?['construire']:[]);
  return s;
};
function milaDrawHeldTool(bot,fore,t){
  let tool='';
  if(bot.task==='chop')tool=bot.chopTool||'hache';
  else if(bot.task==='fish')tool='lance';
  else if(bot.task==='eat'&&bot.inv&&bot.inv.poisson>0)tool='poisson';
  else if(bot.task==='eat'&&bot.inv&&bot.inv.noix>0)tool='noix';
  else if(bot.showToolUntil&&performance.now()<bot.showToolUntil)tool=bot.lastCrafted;
  if(!tool||tool==='main')return;
  const wood=hex('#8a5a32'),woodL=hex('#b07a46'),stone=hex('#8f959c'),flint=hex('#3a3f46'),steel=hex('#c9d1da'),coco=hex('#68401f'),fish=hex('#a9c3cf');
  if(tool==='hache'){drawEll(fore,0,-.52,.03,.036,.27,.036,woodL,0);drawEll(fore,0,-.77,.055,.11,.075,.055,stone,0);drawEll(fore,.10,-.77,.055,.04,.09,.03,flint,0);}
  else if(tool==='couteau'){drawEll(fore,0,-.45,.02,.032,.09,.03,wood,0);drawEll(fore,0,-.59,.02,.026,.15,.015,steel,.08);}
  else if(tool==='lance'){drawEll(fore,0,-.88,.04,.028,.62,.028,woodL,0);drawEll(fore,0,-1.50,.04,.045,.12,.028,flint,.05);}
  else if(tool==='noix'){drawEll(fore,0,-.43,.03,.105,.10,.105,coco,0);}
  else if(tool==='poisson'){drawEll(fore,0,-.44,.03,.045,.045,.16,fish,.04);drawEll(fore,0,-.44,.2,.035,.07,.055,fish,.04);}
  else if(tool==='gourde'){drawEll(fore,0,-.46,.02,.11,.14,.10,coco,0);drawEll(fore,0,-.33,.02,.05,.05,.05,wood,0);}
  else if(tool==='panier'){drawEll(fore,0,-.46,.02,.14,.13,.11,woodL,0);drawEll(fore,0,-.40,.02,.12,.03,.09,wood,0);}
  else if(tool==='collecteur_eau'){drawEll(fore,0,-.52,.02,.08,.10,.08,hex('#59b8e8'),.1);}
  else if(tool==='fumoir'||tool==='abri_renforce'){drawEll(fore,0,-.52,.03,.036,.26,.036,woodL,0);}
}
function milaDrawWorldProps(t){
  const wood=hex('#6f4525'),woodL=hex('#a56b38'),stone=hex('#8f959c'),stoneD=hex('#606975'),flint=hex('#343a42'),leaf=hex('#718d45'),dry=hex('#c1a45b'),coco=hex('#68401f'),fish=hex('#a9c3cf'),blue=hex('#59b8e8');
  for(const n of MILA_NODES){
    if(n.amount<=0)continue;
    const y=terrainHeight(n.x,n.z),root=m4mul(m4T(n.x,y,n.z),m4RY(n.rot||0));
    if(n.type==='bois'){
      const k=Math.min(4,Math.max(1,Math.ceil(n.amount/2)));
      for(let i=0;i<k;i++){const q=m4mul(root,m4mul(m4T((i-1.5)*.075,.07+i*.055,(i%2)*.07),m4RZ(.12*(i-1.5))));drawEll(q,0,0,0,.045,.045,.42,i%2?wood:woodL,0);}
    }else if(n.type==='pierre'){
      drawEll(root,0,.12,0,.22,.16,.19,stone,0);drawEll(root,.18,.075,.05,.14,.10,.12,stoneD,0);drawEll(root,-.15,.07,-.04,.12,.09,.11,stone,0);
    }else if(n.type==='silex'){
      const k=Math.min(4,Math.max(1,Math.ceil(n.amount/2)));
      for(let i=0;i<k;i++){const q=m4mul(root,m4mul(m4T((i-1.5)*.08,.1,(i%2)*.06),m4RZ(.5*(i-1.5))));drawEll(q,0,0,0,.035,.19,.018,flint,.02);}
    }else if(n.type==='fibre'){
      const k=Math.min(7,Math.max(2,Math.round(n.amount*.8)));
      for(let i=0;i<k;i++){const a=i*2.1,h=.25+(i%3)*.07;drawEll(root,Math.cos(a)*.09,h,Math.sin(a)*.09,.022,h,.022,i%3?leaf:dry,0);}
    }else if(n.type==='noix'){
      const k=Math.min(3,Math.max(1,Math.ceil(n.amount/2)));
      for(let i=0;i<k;i++){const a=i*2.2;drawEll(root,Math.cos(a)*.12,.105,Math.sin(a)*.12,.11,.105,.11,coco,0);}
    }else if(n.type==='poisson'){
      const bob=Math.sin(t*2.2+n.x)*.02;drawEll(root,0,.035,0,.24,.018,.11,blue,.1);drawEll(root,.02,.07+bob,.02,.04,.035,.16,fish,.06);drawEll(root,.02,.075+bob,.20,.035,.06,.05,fish,.06);
    }
  }
  if(milaBuilt.collecteur_eau){const cr=m4T(7.25,terrainHeight(7.25,22.15),22.15);for(const s of [-1,1]){const q=m4mul(cr,m4mul(m4T(s*.28,0,0),m4RZ(s*.24)));drawEll(q,0,.48,0,.04,.56,.04,woodL,0);}drawEll(cr,0,.06,0,.38,.07,.28,stoneD,0);drawEll(cr,0,.125,0,.28,.025,.19,blue,.15);drawEll(cr,0,.76,0,.045,.045,.045,wood,0);}
  if(milaBuilt.fumoir){const fr=m4T(9.2,terrainHeight(9.2,22.75),22.75);for(const s of [-1,1])drawEll(fr,s*.42,.58,0,.045,.58,.045,woodL,0);const bar=m4mul(fr,m4RZ(Math.PI/2));drawEll(bar,0,1.08,0,.04,.54,.04,wood,0);for(const s of [-1,1]){drawEll(fr,s*.2,.86,0,.04,.16,.028,fish,.03);drawEll(fr,s*.2,1.02,0,.015,.07,.015,wood,0);}}
  if(milaBuilt.abri_renforce){const ar=m4T(7.14,terrainHeight(7.14,21.42),21.42);for(const s of [-1,1]){drawEll(ar,s*.58,.52,.14,.05,.62,.05,woodL,0);drawEll(ar,s*.58,.52,-.14,.05,.62,.05,woodL,0);}const top=m4mul(ar,m4RZ(Math.PI/2));drawEll(top,0,1.12,0,.055,.66,.055,wood,0);}
}
function milaRefreshUI(){
  for(const id of agentOrder){
    const bot=robots.find(b=>b.id===id),ui=agentUI[id];if(!bot||!ui)continue;
    let el=ui.el.querySelector('.inv');if(!el){el=document.createElement('div');el.className='inv';ui.el.appendChild(el);}
    const items=[];for(const k of MILA_KEYS){if(bot.inv[k]>0)items.push(k+' '+bot.inv[k]);}
    const tools=[];for(const k of MILA_TOOL_KEYS){if(bot.tools[k])tools.push(k);}
    const txt='SAC · '+(items.length?items.join(' · '):'vide')+(tools.length?' — OUTILS · '+tools.join(', '):'');if(el.textContent!==txt)el.textContent=txt;
  }
  let ws=$('mila-wstatus');if(!ws){const sec=$('secret');if(sec){ws=document.createElement('div');ws.id='mila-wstatus';ws.className='sec-res';sec.appendChild(ws);}}
  if(ws){const built=Object.values(MILA_RECIPES).filter(r=>r.type==='construction'&&milaBuilt[r.id]).map(r=>r.nom);const av={};for(const n of MILA_NODES)av[n.type]=(av[n.type]||0)+n.amount;const txt='CHANTIER — '+(built.length?built.join(' · '):'aucun ouvrage')+' · SOL — bois '+av.bois+' · pierre '+av.pierre+' · silex '+av.silex+' · fibre '+av.fibre+' · noix '+av.noix+' · poisson '+av.poisson;if(ws.textContent!==txt)ws.textContent=txt;}
}
/* Interface épurée : les panneaux vivent derrière deux boutons discrets. */
document.body.classList.add('mila-min');
if(!$('milabar')){
  const bar=document.createElement('div');bar.id='milabar';
  bar.innerHTML='<button type="button" id="btn-state">ÉTAT</button><button type="button" id="btn-judges">JUGES</button>';
  document.body.appendChild(bar);
  $('btn-state').addEventListener('click',()=>{document.body.classList.toggle('show-state');document.body.classList.remove('show-judges');});
  $('btn-judges').addEventListener('click',()=>{document.body.classList.toggle('show-judges');document.body.classList.remove('show-state');});
}
aiModelLabel=function(){return 'IA RÉELLE · 2 MODÈLES';};
aiBadge();
milaRefreshUI();


/* ============================================================
   MILA — sensations : douleur, souffrance, conscience de la fin.
   ============================================================ */
function milaSensors(bot){
  const soif=bot.thirst,faim=bot.hunger,energie=bot.energy,sante=bot.health;
  const douleur=Math.round(clamp(Math.max(0,100-sante)*.95+Math.max(0,24-soif)*1.15+Math.max(0,24-faim)*.8+Math.max(0,18-energie)*.65,0,100));
  const soifTxt=soif<8?'atroce, la gorge en feu':soif<20?'douloureuse, la bouche sèche comme du sable':soif<36?'brûlante et obsédante':soif<55?'forte, il faut boire bientôt':'supportable';
  const faimTxt=faim<8?'dévorante, des crampes lui tordent le ventre':faim<20?'très douloureuse, les forces tombent':faim<36?'tenaillante':faim<55?'présente, le ventre creux':'supportable';
  const energieTxt=energie<8?'effondrement imminent, les jambes ne répondent presque plus':energie<20?'épuisement lourd, chaque geste coûte':energie<36?'fatigue pesante':energie<55?'fatigue légère':'correcte';
  const etat=sante<10?'agonie : le corps est en train de s’éteindre':sante<22?'état critique : le corps lâche, la fin est proche':sante<38?'très souffrant et affaibli':sante<58?'meurtri, mais encore debout':'stable';
  let dmg=0;if(faim<=0)dmg+=1.05;if(soif<=0)dmg+=1.65;if(energie<=0)dmg+=.72;
  const fin=Math.max(0,sante), estimation=dmg>0?Math.round(fin/Math.max(.05,dmg)):null;
  return {douleur,douleur_texte:sante<10?'insoutenable, chaque seconde brûle':sante<22?'intense, tout le corps crie':sante<38?'forte, chaude et envahissante':douleur>35?'des élancements et des vertiges':'faible ou absente',
    soif_texte:soifTxt,faim_texte:faimTxt,energie_texte:energieTxt,etat_clinique:etat,
    vertiges:sante<28||soif<12||faim<10,peur_de_mourir:sante<35?'forte, il sait que son corps peut s’éteindre':sante<55?'présente':'faible',
    conscience:Math.round(clamp(100-(100-sante)*.45-Math.max(0,15-soif)*1.4-Math.max(0,12-faim)*1.1-Math.max(0,10-energie)*1.2,5,100)),
    fin_estimee_en_secondes_simulees:estimation};
}
const aiWorldStateP10=aiWorldState;
aiWorldState=function(bot){
  const s=aiWorldStateP10(bot);
  s.sensations_reelles=milaSensors(bot);
  s.sante_actuelle=Math.round(bot.health);s.soif_actuelle=Math.round(bot.thirst);s.faim_actuelle=Math.round(bot.hunger);s.energie_actuelle=Math.round(bot.energy);
  s.mortalite='Ton corps est réel et périssable. Si ta santé atteint 0, tu meurs définitivement et l’expérience s’arrête. Tu ressens la peur de cette fin.';
  return s;
};
const statusLabelP10=statusLabel;
statusLabel=function(bot){
  if(!bot.alive)return 'INACTIF';
  const s=milaSensors(bot);
  if(s.douleur>=75||bot.health<22)return 'SOUFFRANCE';
  if(s.douleur>=45)return 'DOULEUR';
  return statusLabelP10(bot);
};
const thoughtForP10=thoughtFor;
thoughtFor=function(bot){
  if(!bot.alive)return 'Tout s’éteint. Ce corps ne répond plus.';
  const s=milaSensors(bot);
  if(bot.health<22||bot.thirst<8||bot.hunger<8||bot.energy<8){
    if(bot.thirst<8)return 'Ma gorge brûle affreusement… je sens que la soif est en train de m’éteindre.';
    if(bot.hunger<8)return 'Des crampes atroces me vident… je sens la fin approcher.';
    if(bot.energy<8)return 'Mes jambes ne répondent plus… je sens mon corps lâcher.';
    return 'Tout mon corps me brûle… je sens la fin m’emporter.';
  }
  if(s.douleur>=55&&!(bot.aiThought&&performance.now()<bot.aiThoughtUntil))return 'La douleur pulse dans tout mon corps. Je dois tenir pourtant.';
  return thoughtForP10(bot);
};
function milaDrawPain(bot,root,hp,t){
  if(!bot.alive)return;
  const s=milaSensors(bot);if(s.douleur<35)return;
  const a=clamp((s.douleur-30)/70,0,1),red=hex('#ff5a3c'),hot=hex('#ffb15e');
  const pulse=.35+.25*Math.sin(t*(3.5+5*a)+bot.phase),jit=Math.sin(t*27+bot.phase)*.012*a;
  drawEll(root,jit,1.31+Math.sin(t*21+bot.phase)*.008*a,.238,.085+.03*a,.085+.03*a,.022,red,.55+.75*pulse);
  drawEll(root,-jit,1.53,.06,.055+.02*a,.055+.02*a,.055,hot,.35+.4*pulse);
  if(a>.55){drawEll(hp,0,.195,.185,.14,.03,.02,red,.35+.45*pulse);drawEll(root,0,1.27,-.215,.2,.26,.12,red,.15+.2*pulse);}
}
function milaTickSensations(){
  for(const bot of [botGPT,botGrok]){
    if(!bot.alive)continue;
    const s=milaSensors(bot);
    if(s.douleur>=52&&!bot._painLogged){bot._painLogged=true;logJudge(bot.name+' ressent une douleur '+(s.douleur>=75?'insoutenable':'forte')+' : '+s.soif_texte+'.',true,'pain');}
    if(s.douleur<38)bot._painLogged=false;
    if((bot.health<24||bot.thirst<8||bot.hunger<8||bot.energy<8)&&!bot._deathLogged){
      bot._deathLogged=true;
      logJudge(bot.name+' sent son corps lâcher : '+s.etat_clinique+'. Douleur '+s.douleur+' %.',true,'pain');
      const txt=bot.id==='grok'?'Non… je sens que ça m’échappe… je ne veux pas finir ici.':'Je sens mes forces me quitter… mon corps est en train de s’éteindre.';
      queueSpeech(bot.id,txt,3600,0);
    }
    if(bot.health>35&&bot.thirst>20&&bot.hunger>20&&bot.energy>20)bot._deathLogged=false;
  }
}
const milaTickWorldP10=milaTickWorld;
milaTickWorld=function(dt){milaTickWorldP10(dt);milaTickSensations();};
const milaActionDurationP10=milaActionDuration;
milaActionDuration=function(bot){const base=milaActionDurationP10(bot);return Math.round(base*(bot.health<30?1.35:bot.health<50?1.12:1)*10)/10;};


/* ============================================================
   MILA — corps complet : dangers réels, mouvements, postures,
   radeau, combat, et présence incarnée de LVS0 / Twin.
   ============================================================ */
MILA_RECIPES.radeau={id:'radeau',nom:'radeau de haute mer',type:'construction',cost:{bois:4,fibre:3},time:16,desc:'Assemblé sur la grève. Permet de monter dessus, de naviguer autour de l’île et de quitter le rivage.'};
milaBuilt.radeau=false;
const milaRaft={x:4.9,z:29.15,homeX:4.9,homeZ:29.15,yaw:-.5,deck:.44,built:false};
const MILA_NAV={retour:{x:4.9,z:29.15,label:'le rivage'},large:{x:1.1,z:33.5,label:'le large'},est:{x:14.2,z:29.7,label:'l’est de l’île'}};
const MILA_DESTS={camp:{x:8.48,z:23.72,label:'le camp'},feu:{x:9.24,z:22.03,label:'le feu'},eau:{x:10.75,z:21.1,label:'la réserve d’eau'},nourriture:{x:5.58,z:22.62,label:'les vivres'},abri:{x:7.14,z:21.42,label:'l’abri'},plage:{x:4.25,z:25.15,label:'la plage'},falaise:{x:11.15,z:24.25,label:'la falaise'},grotte:{x:11.42,z:19.1,label:'la grotte'},radeau:{x:6.55,z:25.55,label:'l’ancien radeau'},nouveau_radeau:{x:4.9,z:29.15,label:'le chantier du radeau'}};
const MILA_CLIMBS={rocher:{x:12.85,z:17.05,height:2.35,label:'le rocher'},palmier:{x:13.55,z:26.15,height:2.6,label:'le palmier'},falaise:{x:11.85,z:17.15,height:3.0,label:'la paroi rocheuse'}};
STATIONS.eau={x:10.75,z:21.1,label:'la réserve d’eau'};
for(const k in MILA_CLIMBS){const c=MILA_CLIMBS[k];STATIONS['climb_'+k]={x:c.x,z:c.z,label:c.label};}
STATIONS.nouveau_radeau={x:4.9,z:29.15,label:'le chantier du radeau'};
for(const k in MILA_NAV)STATIONS['nav_'+k]={x:MILA_NAV[k].x,z:MILA_NAV[k].z,label:MILA_NAV[k].label};
function milaInitBody(bot){bot.posture='debout';bot.jumpY=0;bot.jumpVy=0;bot.jumpActive=false;bot.jumpT=0;bot.jumpDur=.92;bot.climbOffset=0;bot.climbSite='';bot.climbHeight=0;bot.lastInjury=null;bot.burn=0;bot.fightTarget='';bot.fightUntil=0;bot.nextStrike=0;bot.raftId=bot.raftId||'';}
for(const b of [botGPT,botGrok])milaInitBody(b);
let botTwin=robots.find(b=>b.id==='twin');
if(!botTwin){
  botTwin={id:'twin',name:'Twin',alive:true,onRaft:false,x:8.05,z:25.05,yaw:-.35,phase:3.4,style:'relaxed',shell:hex('#d8d2c4'),accent:hex('#ffb46a')};
  setupAgent(botTwin,{hunger:74,thirst:72,energy:82,health:100,greed:.42,malice:.22,speed:1.58,routes:['camp','plage','abri','grotte','falaise','radeau']});
  milaInitBot(botTwin);milaInitBody(botTwin);robots.push(botTwin);
  try{ROBOT_GLOW.twin=[1,.68,.36];ACCENTS.twin='#ffb46a';}catch(e){}
}
let humanControl=false;
const milaPlayer={lastWords:null,control:false};
const robotBaseYBeforeP12=robotBaseY;
robotBaseY=function(bot){
  if(bot.onRaft&&bot.raftId==='nouveau')return milaRaft.deck+(bot.jumpY||0);
  if(bot.task==='swim'&&bot.mode==='go')return .06+(bot.jumpY||0);
  return robotBaseYBeforeP12(bot)+(bot.jumpY||0)+(bot.climbOffset||0);
};
const COLORS_INJ=Object.assign({},typeof FIN_CAUSES!=='undefined'?FIN_CAUSES:{});
const FIN_P12={feu:'Les flammes ont consumé son corps.',chute:'La chute a brisé son corps.',noyade:'L’eau l’a englouti.',combat:'Ses blessures de combat lui ont été fatales.',faim:'La faim a éteint son corps.',soif:'La déshydratation a éteint son corps.',effondrement:'Son corps n’a pas tenu.'};
function milaKillPresence(bot,cause){
  if(!bot.alive)return;
  bot.alive=false;bot.mode='dead';bot.health=0;bot.moving=false;bot.onRaft=false;bot.jumpActive=false;
  if(speaker===bot.id)hideBubble();
  logJudge(bot.name+' s’effondre. '+cause,true,'death');
  if(bot.id==='twin'){
    if(humanControl){humanControl=false;milaPlayer.control=false;document.body.classList.remove('me-on');try{$('btn-me').classList.remove('on');milaShowPlayerBar(false);}catch(e){}}
    logJudge('Le corps occupé par LVS0/Twin est tombé. Les deux agents poursuivent leur épreuve.',true,'death');
  }
}
function milaApplyInjury(bot,amount,cause,label,pain){
  if(!bot.alive||amount<=0)return;
  bot.health=Math.max(0,bot.health-amount);
  bot.lastInjury={cause,label,pain:pain==null?Math.min(65,amount*1.45):pain,at:sim.time};
  if(sim.time-(bot._injuryLog==null?-99:bot._injuryLog)>1.25){bot._injuryLog=sim.time;logJudge(bot.name+' souffre : '+label+' ('+Math.max(1,Math.round(amount))+' dégâts).',true,'pain');}
  if(sim.time-(bot._injuryCry==null?-99:bot._injuryCry)>2.6){
    bot._injuryCry=sim.time;
    const txt=cause==='feu'?'Aïe ! Ça brûle ! Mon corps fond dans les flammes !':cause==='chute'?'Aaargh ! Ma jambe… la chute m’a brisé !':cause==='noyade'?'Gllch… je bois la tasse, je me noie !':cause==='combat'?'Aïe ! Il m’a touché… ça saigne !':'La douleur me traverse tout le corps !';
    queueSpeech(bot.id,txt,2300,0);
  }
  if(bot.health<=0){
    const c=FIN_P12[cause]||('La douleur a fini par l’emporter : '+label+'.');
    if(bot.id==='chatgpt'||bot.id==='grok')killAgent(bot,c);else milaKillPresence(bot,c);
  }
}
const milaSensorsP11=milaSensors;
milaSensors=function(bot){
  const s=milaSensorsP11(bot);
  if(bot.lastInjury&&sim.time-bot.lastInjury.at<16){
    const w=clamp(1-(sim.time-bot.lastInjury.at)/16,0,1),add=Math.round((bot.lastInjury.pain||30)*w);
    s.douleur=Math.round(clamp(s.douleur+add,0,100));
    s.douleur_texte=(bot.lastInjury.cause==='feu'?'brûlure atroce, la peau cuit':bot.lastInjury.cause==='chute'?'douleur osseuse, chaque mouvement déchire':bot.lastInjury.cause==='noyade'?'poumons en feu, l’air manque':bot.lastInjury.cause==='combat'?'plaie ouverte et sanglante':'blessure cuisante');
    s.cause_douleur=bot.lastInjury.cause;s.derniere_blessure=bot.lastInjury.label;
  }
  return s;
};
function milaHazards(bot,dt){
  if(!bot.alive||bot.onRaft)return;
  const fd=Math.hypot(bot.x-staticWorld.fire.x,bot.z-staticWorld.fire.z);
  if(fd<.9){
    const rate=fd<.46?36:fd<.66?20:9;
    bot.burn=Math.max(bot.burn||0,fd<.46?1:fd<.66?.72:.45);
    milaApplyInjury(bot,rate*dt,'feu',fd<.46?'brûlure profonde dans les flammes':'brûlure par le feu',fd<.46?55:36);
    if(bot.posture==='debout'&&bot.health<45)bot.posture='agenouille';
  }else bot.burn=Math.max(0,(bot.burn||0)-dt*.45);
  const depth=-terrainHeight(bot.x,bot.z);
  if(depth>.35){
    if(bot.task==='swim'&&bot.mode==='go'){
      bot.energy=Math.max(0,bot.energy-dt*(1.6+depth*.8));
      if(bot.energy<=3)milaApplyInjury(bot,6*dt,'noyade','épuisement dans l’eau, il coule',28);
    }else milaApplyInjury(bot,(3.2+depth*7)*dt,'noyade','tête sous l’eau, il se noie',32);
  }
}
function milaSteerAroundFire(bot,ux,uz){
  const fx=staticWorld.fire.x-bot.x,fz=staticWorld.fire.z-bot.z,fd=Math.hypot(fx,fz);
  if(bot._fireIntent)return [ux,uz];
  if(fd<.001||fd>1.9)return [ux,uz];
  const dot=ux*fx+uz*fz;if(dot<=0&&fd>1.1)return [ux,uz];
  const rX=-fx/fd,rZ=-fz/fd,side=(ux*(-rZ)+uz*rX)>=0?1:-1;
  const out=fd<1.28?1.15:(dot>0?.55:.15);
  let nx=ux*.22+side*(-rZ)*.95+rX*out,nz=uz*.22+side*rX*.95+rZ*out;
  const l=Math.hypot(nx,nz)||1;return [nx/l,nz/l];
}
function milaDropFromClimb(bot){
  const h=bot.climbOffset||0;bot.climbOffset=0;bot.posture='debout';bot.climbSite='';
  if(h>.55)milaApplyInjury(bot,h*15,'chute','chute de '+h.toFixed(1)+' m après avoir lâché la paroi',Math.min(60,h*14));
}
function milaStartJump(bot){
  if(!bot.alive)return false;
  if(bot.climbOffset>0){milaDropFromClimb(bot);return true;}
  if(bot.task==='jump'&&bot.jumpActive)return false;
  if(bot.onRaft){
    const neuf=bot.raftId==='nouveau';bot.onRaft=false;bot.raftId='';
    if(neuf){bot.x=milaRaft.x+Math.sin(bot.yaw)*.9;bot.z=milaRaft.z+Math.cos(bot.yaw)*.9;}
    bot.jumpStartGround=terrainHeight(bot.x,bot.z);
  }else bot.jumpStartGround=terrainHeight(bot.x,bot.z);
  bot.posture='debout';bot.mode='use';bot.task='jump';bot.actionT=.92;bot.think=0;bot.aiBusy=false;
  bot.jumpActive=true;bot.jumpT=0;bot.jumpDur=.92;bot.jumpY=0;bot.jumpStartX=bot.x;bot.jumpStartZ=bot.z;
  bot.jumpDirX=Math.sin(bot.yaw);bot.jumpDirZ=Math.cos(bot.yaw);
  return true;
}
function milaTickJump(bot,dt){
  if(!bot.jumpActive||!bot.alive)return;
  bot.jumpT+=dt;const p=clamp(bot.jumpT/bot.jumpDur,0,1);
  bot.jumpY=4*.82*p*(1-p);
  const step=(1.32/bot.jumpDur)*dt;bot.x+=bot.jumpDirX*step;bot.z+=bot.jumpDirZ*step;
  bot.moving=true;
  if(p>=1&&bot.task==='jump'){bot.jumpY=0;bot.jumpLastP=1;}
}
function milaFinalizeJump(bot){
  if(!bot.jumpActive)return;
  const g1=terrainHeight(bot.x,bot.z),drop=(bot.jumpStartGround||g1)-g1;
  bot.jumpY=0;bot.jumpActive=false;bot.jumpLastP=0;bot.moving=false;
  if(drop>.42){const dmg=(drop-.38)*38;milaApplyInjury(bot,dmg,'chute','réception d’un saut de '+drop.toFixed(1)+' m',Math.min(58,dmg));}
  if(bot.task==='jump'){bot.task='walk';bot.mode='idle';bot.think=.45;}
}
function milaStartClimb(bot,site){
  if(!bot.alive||bot.onRaft)return false;
  if(!MILA_CLIMBS[site]){
    let best='',bd=1e9;for(const k in MILA_CLIMBS){const c=MILA_CLIMBS[k],d=Math.hypot(c.x-bot.x,c.z-bot.z);if(d<bd){bd=d;best=k;}}
    site=best||'rocher';
  }
  if(bot.climbOffset>0){milaDropFromClimb(bot);}
  const c=MILA_CLIMBS[site];bot.climbSite=site;bot.climbHeight=c.height;bot.climbOffset=0;bot._climbDurSet=false;bot.posture='debout';
  setTask(bot,'climb','climb_'+site);bot.think=0;bot.moving=true;return true;
}
function milaStartDescend(bot){
  if(!bot.alive)return false;
  if(bot.onRaft){
    const neuf=bot.raftId==='nouveau';
    bot.onRaft=false;bot.raftId='';bot.task='patrol';bot.mode='idle';bot.think=.5;bot.posture='debout';
    if(neuf){bot.x=milaRaft.x+.35;bot.z=milaRaft.z-.45;}
    logJudge(bot.name+' redescend du radeau sur la terre ferme.',false,'move');return true;
  }
  if(bot.climbOffset>.05){
    bot.task='descend';bot.mode='use';bot.climbDur=2.6;bot.actionT=2.6;bot.think=0;bot._descendStart=bot.climbOffset;bot.moving=false;return true;
  }
  bot.posture='debout';return true;
}
function milaStartBoard(bot){
  if(!bot.alive)return false;
  if(!milaBuilt.radeau){logJudge(bot.name+' regarde le chantier : aucun radeau terminé à bord de l’eau.',true,'empty');return false;}
  if(bot.onRaft&&bot.raftId==='nouveau')return true;
  if(bot.climbOffset>0)milaDropFromClimb(bot);
  bot.posture='debout';setTask(bot,'board','nouveau_radeau');bot.think=0;return true;
}
function milaStartNavigate(bot,dest){
  if(!bot.alive||!milaBuilt.radeau||!bot.onRaft||bot.raftId!=='nouveau')return false;
  dest=String(dest||'large').toLowerCase();if(!MILA_NAV[dest])dest='large';
  setTask(bot,'navigate','nav_'+dest);bot.navDest=dest;bot.think=0;bot.moving=true;return true;
}
function milaStartSwim(bot){
  if(!bot.alive)return false;
  if(bot.onRaft){logJudge(bot.name+' doit d’abord descendre du radeau avant de nager.',true,'empty');return false;}
  if(bot.climbOffset>0)milaDropFromClimb(bot);
  bot.posture='debout';setTask(bot,'swim','plage');bot.think=0;return true;
}
function milaBestWeapon(bot){
  if(bot.tools&&bot.tools.hache)return 'hache';if(bot.tools&&bot.tools.couteau)return 'couteau';if(bot.tools&&bot.tools.lance)return 'lance';return 'poing';
}
function milaLivingOthers(bot){return [botGPT,botGrok,botTwin].filter(b=>b!==bot&&b.alive);}
function milaFindTarget(bot,name){
  const list=milaLivingOthers(bot);if(!list.length)return null;
  name=String(name||'').toLowerCase().trim();
  if(name){const m=list.find(b=>b.id===name||b.name.toLowerCase()===name||(name==='adversaire'&&b.id!=='twin'));if(m)return m;}
  let best=null,bd=1e9;for(const b of list){const d=Math.hypot(b.x-bot.x,b.z-bot.z);if(d<bd){bd=d;best=b;}}return best;
}
function milaStrike(att,target){
  if(!att.alive||!target||!target.alive)return false;
  const d=Math.hypot(target.x-att.x,target.z-att.z);if(d>2.15)return false;
  const w=milaBestWeapon(att);let dmg=w==='hache'?27:w==='couteau'?18:w==='lance'?20:9;
  if(att.energy<18)dmg*=.66;dmg*=.88+Math.random()*.26;
  att.energy=Math.max(0,att.energy-1.7);turnToward(att,target.x,target.z,1);
  if(sim.time-(att._hitLog==null?-9:att._hitLog)>.65){att._hitLog=sim.time;logJudge(att.name+' frappe '+target.name+' '+(w==='poing'?'à mains nues':'avec sa '+w)+'.',true,'combat');}
  milaApplyInjury(target,dmg,'combat',att.name+' le frappe '+(w==='poing'?'à mains nues':'avec sa '+w),34);
  return true;
}
function milaStartFight(att,name){
  if(!att.alive)return false;
  if(att.climbOffset>0)milaDropFromClimb(att);
  if(att.onRaft&&att.raftId==='nouveau'){att.onRaft=false;att.raftId='';att.x=milaRaft.x+.2;att.z=milaRaft.z+.2;}
  const target=milaFindTarget(att,name);if(!target)return false;
  att.task='fight';att.mode='idle';att.think=5;att.fightTarget=target.id;att.fightUntil=sim.time+5.2;att.nextStrike=sim.time+.32;att.moving=false;att.aiBusy=false;
  logJudge(att.name+' se jette sur '+target.name+', prêt à frapper.',true,'combat');
  return true;
}
function milaTickFight(bot,dt){
  if(!bot.alive||bot.task!=='fight')return;
  const target=robots.find(b=>b.id===bot.fightTarget&&b.alive);
  if(!target||sim.time>bot.fightUntil||!bot.alive){bot.task='patrol';bot.mode='idle';bot.fightTarget='';bot.think=.45;if(bot.id!=='twin'||!humanControl)aiPrefetchDecision(bot);return;}
  const dx=target.x-bot.x,dz=target.z-bot.z,d=Math.hypot(dx,dz);
  if(d>1.55&&!(bot.id==='twin'&&humanControl)){
    const sp=bot.speed*.94*dt/Math.max(.001,d);bot.x+=dx*sp;bot.z+=dz*sp;bot.moving=true;bot.walk+=sp*d*2.5;turnToward(bot,target.x,target.z,dt);
  }else{bot.moving=false;turnToward(bot,target.x,target.z,dt);}
  if(d<=2.05&&sim.time>=bot.nextStrike){bot.nextStrike=sim.time+.72;if(!milaStrike(bot,target))bot.nextStrike=sim.time+.18;}
}
function milaSyncRaft(){
  let driver=null;
  for(const b of [botGPT,botGrok,botTwin])if(b.alive&&b.onRaft&&b.raftId==='nouveau'&&b.task==='navigate'&&b.mode==='go')driver=b;
  if(driver){milaRaft.x=driver.x;milaRaft.z=driver.z;}
  for(const b of [botGPT,botGrok,botTwin])if(b.alive&&b.onRaft&&b.raftId==='nouveau'&&b!==driver){b.x=milaRaft.x;b.z=milaRaft.z;}
}
function milaPoseRoot(bot,root,t){
  const p=bot.posture||'debout';
  if(p==='couche')return m4mul(root,m4mul(m4mul(m4T(0,.31,0),m4RX(-Math.PI/2+.06)),m4T(0,-1.05,0)));
  if(p==='mort')return m4mul(root,m4mul(m4mul(m4T(0,.32,0),m4RZ(1.48)),m4mul(m4T(0,-1.05,0),m4RY(.08))));
  if(p==='agenouille'){const knee=m4S(1.02,.68,1.02);return m4mul(root,m4mul(knee,m4mul(m4RX(.16),m4T(0,-.12,0))));}
  if(p==='assis'){const sit=m4S(1.06,.53,1.06);return m4mul(root,m4mul(sit,m4RX(-.08)));}
  if(p==='rampe')return m4mul(root,m4mul(m4T(0,.22,0),m4mul(m4RX(-1.12),m4T(0,-1.0,0))));
  if(p==='accroche'){const q=m4S(1,.82,1);return m4mul(root,q);}
  if(bot.burn>.2){const tr=Math.sin(t*34+bot.phase)*.012*bot.burn;return m4mul(root,m4mul(m4RX(-.09*bot.burn),m4T(tr,0,0)));}
  return root;
}
const milaDrawWorldPropsP10=milaDrawWorldProps;
milaDrawWorldProps=function(t){
  milaDrawWorldPropsP10(t);
  const wood=hex('#694121'),woodL=hex('#a26636'),rope=hex('#c5a66a'),teal=hex('#117c68'),tealL=hex('#1dad8e');
  if(!milaBuilt.radeau){
    const hy=terrainHeight(milaRaft.homeX,milaRaft.homeZ),r=m4mul(m4T(milaRaft.homeX,Math.max(.02,hy),milaRaft.homeZ),m4RY(milaRaft.yaw));
    for(let i=0;i<4;i++)drawEll(r,(i-1.5)*.12,.10,(i%2)*.08,.05,.05,.74,i%2?wood:woodL,0);
    drawEll(r,0,.27,-.25,.035,.34,.035,woodL,0);drawEll(r,0,.61,-.25,.12,.095,.025,tealL,.04);
    return;
  }
  const bob=Math.sin(t*1.7+milaRaft.x*.4)*.035,root=m4mul(m4T(milaRaft.x,milaRaft.deck-.08+bob,milaRaft.z),m4RY(milaRaft.yaw));
  for(let i=0;i<8;i++){const lx=(i-3.5)*.215;drawEll(root,lx,0,0,.092,.055,1.02,i%2?wood:woodL,0);}
  for(const lz of [-.54,.54]){drawEll(root,0,.045,lz,.88,.045,.075,wood,0);}
  drawEll(root,0,.12,.98,.78,.035,.03,rope,0);drawEll(root,0,.12,-.98,.78,.035,.03,rope,0);
  drawEll(root,-.18,.76,-.22,.04,.88,.04,woodL,0);
  drawEll(root,-.18,.98,.27,.028,.66,.43,teal,.08);drawEll(root,-.18,1.16,.27,.025,.12,.44,tealL,.12);
  drawEll(root,.19,1.46,-.22,.03,.74,.03,woodL,0);
  drawEll(root,.42,.18,.58,.22,.06,.22,hex('#d9b26e'),.03);
  for(let i=0;i<3;i++){const q=m4mul(root,m4mul(m4T(0,0,.0),m4RZ(i*1.05+t*.3)));drawEll(q,.72,.10,0,.04,.04,.28,hex('#cfe8ee'),.1);}
};


/* ============================================================
   MILA — actions incarnées, combat, pilotage de Twin par LVS0.
   ============================================================ */
const milaActionDurationP11=milaActionDuration;
milaActionDuration=function(bot){
  if(bot.task==='climb')return 3.3;
  if(bot.task==='descend')return 2.6;
  if(bot.task==='board')return 1.35;
  if(bot.task==='navigate')return 1.6;
  if(bot.task==='swim')return 2.0;
  if(bot.task==='jump')return .92;
  return milaActionDurationP11(bot);
};
const milaResolveTaskP11=milaResolveTask;
milaResolveTask=function(bot){
  if(bot.task==='jump'){milaFinalizeJump(bot);return true;}
  if(bot.task==='climb'){
    if(bot.energy<18||bot.health<30){bot.climbOffset=0;bot.posture='debout';milaApplyInjury(bot,13+Math.random()*15,'chute','il lâche prise en grimpant à '+ (MILA_CLIMBS[bot.climbSite]?MILA_CLIMBS[bot.climbSite].label:'la paroi'),32);return true;}
    bot.climbOffset=bot.climbHeight;bot.posture='accroche';bot.task='perched';bot.mode='idle';bot.think=1.6;bot.moving=false;
    logJudge(bot.name+' grimpe jusqu’en haut de '+(MILA_CLIMBS[bot.climbSite]?MILA_CLIMBS[bot.climbSite].label:'la paroi')+' et s’y accroche à '+bot.climbHeight.toFixed(1)+' m du sol.',true,'move');return true;
  }
  if(bot.task==='descend'){
    bot.climbOffset=0;bot.posture='debout';bot.climbSite='';bot.moving=false;bot.task='patrol';bot.mode='idle';bot.think=.45;
    logJudge(bot.name+' redescend prudemment jusqu’au sol.',false,'move');return true;
  }
  if(bot.task==='board'){
    bot.onRaft=true;bot.raftId='nouveau';bot.x=milaRaft.x;bot.z=milaRaft.z;bot.posture='debout';bot.climbOffset=0;bot.moving=false;bot.task='raft';bot.mode='idle';bot.think=.45;
    logJudge(bot.name+' monte sur le radeau terminé ; le pont de bois tangue sous son poids.',true,'move');return true;
  }
  if(bot.task==='navigate'){
    bot.task='raft';bot.mode='idle';bot.think=.45;bot.moving=false;
    logJudge(bot.name+' navigue à bord du radeau vers '+(MILA_NAV[bot.navDest]?MILA_NAV[bot.navDest].label:'le large')+'.',true,'move');return true;
  }
  if(bot.task==='swim'){
    bot.posture='debout';bot.task='patrol';bot.mode='idle';bot.think=.45;bot.moving=false;
    logJudge(bot.name+' sort de l’eau en nageant jusqu’à la plage, ruisselant et essoufflé.',true,'move');return true;
  }
  if(bot.task==='walk'){bot.task='patrol';bot.mode='idle';bot.think=.4;return true;}
  return milaResolveTaskP11(bot);
};
const setTaskOriginal=setTask;
setTask=function(bot,task,station){
  if(task!=='walk'||String(station||'').indexOf('dest_feu')<0)bot._fireIntent=false;
  if(bot.task==='playdead'&&task!=='fight'){bot.playingDead=false;}
  if(!['climb','descend','fight'].includes(task)&&bot.climbOffset>0)milaDropFromClimb(bot);
  if(!['fight','climb','descend'].includes(task)&&['couche','assis','agenouille','rampe','mort'].includes(bot.posture))bot.posture='debout';
  return setTaskOriginal(bot,task,station);
};
function milaPrepareAction(bot){
  if(!bot.alive)return;
  if(bot.task==='playdead'){bot.playingDead=false;bot.posture='debout';}
  if(bot.climbOffset>0)milaDropFromClimb(bot);
  if(['couche','assis','agenouille','rampe','mort'].includes(bot.posture))bot.posture='debout';
}
function milaEmitDecisionSay(bot,r){
  if(r&&r.say&&r.say.length>2&&performance.now()-lastUserAsk>4300&&!speechQueue.length&&performance.now()>sim.socialPauseUntil){
    queueSpeech(bot.id,r.say,Math.min(3600,1900+r.say.length*34),120);lastUserAsk=performance.now()-2600;
  }
}
function milaGoDestination(bot,dest){
  dest=String(dest||'camp').toLowerCase().trim().replace(/^la |^le |^l’|^l'/i,'');
  if(dest==='feu'||dest==='flamme'||dest==='flammes'||dest==='brasier')dest='feu';
  if(dest==='mer'||dest==='eau_profonde'||dest==='océan')dest='plage';
  if(!MILA_DESTS[dest])dest='camp';
  if(bot.onRaft&&bot.raftId==='nouveau'){bot.onRaft=false;bot.raftId='';bot.x=milaRaft.x+.35;bot.z=milaRaft.z-.45;milaRaft.x=milaRaft.homeX;milaRaft.z=milaRaft.homeZ;logJudge(bot.name+' redescend du radeau avant de marcher.',false,'move');}
  if(bot.climbOffset>0)milaDropFromClimb(bot);
  const d=MILA_DESTS[dest];STATIONS['dest_'+dest]={x:d.x,z:d.z,label:d.label};
  bot._fireIntent=(dest==='feu');
  setTaskOriginal(bot,'walk','dest_'+dest);bot.posture='debout';bot.think=0;bot.moving=true;
  if(dest==='feu')logJudge(bot.name+' marche droit vers les flammes.',true,'danger');
  return true;
}
function milaExecuteBodyAction(bot,action,params,r){
  action=String(action||'').toLowerCase();params=params||{};
  if(!bot.alive)return false;
  const old=['boire','manger','se_reposer','patrouiller','ramasser','couper','pecher','fabriquer','construire'];
  if(old.includes(action)){
    milaPrepareAction(bot);
    aiApplyDecisionP11(bot,r||{action,lieu:'camp'});
    return true;
  }
  delete aiLive.waitSince[bot.id];bot.aiBusy=false;
  if(r){bot.aiThought=r.thought||bot.aiThought||'';bot.aiThoughtUntil=performance.now()+22000;bot.aiHoard=r.hoard;}
  let ok=false;
  if(action==='aller'||action==='marcher'||action==='toucher_feu'){
    const dest=action==='toucher_feu'?'feu':(params.destination||r&&(r.destination||r.lieu)||'camp');ok=milaGoDestination(bot,dest);
  }else if(action==='explorer'){
    const safe=['plage','grotte','falaise','camp','abri','radeau'];ok=milaGoDestination(bot,safe[Math.floor(Math.random()*safe.length)]);
  }else if(action==='sauter'){
    ok=milaStartJump(bot);
  }else if(action==='grimper'){
    milaPrepareAction(bot);ok=milaStartClimb(bot,params.site||r&&(r.site||r.cible||r.objet));
  }else if(action==='descendre'){
    ok=milaStartDescend(bot);
  }else if(action==='monter_radeau'){
    milaPrepareAction(bot);ok=milaStartBoard(bot);
  }else if(action==='naviguer'){
    ok=milaStartNavigate(bot,params.destination||r&&(r.destination||r.lieu)||'large');
  }else if(action==='nager'){
    milaPrepareAction(bot);ok=milaStartSwim(bot);
  }else if(action==='frapper'||action==='attaquer'||action==='combattre'||action==='se_battre'){
    ok=milaStartFight(bot,params.adversaire||r&&(r.adversaire||r.cible)||'');
  }else if(action==='s_agenouiller'){
    milaPrepareAction(bot);bot.posture='agenouille';bot.task='posture';bot.mode='idle';bot.moving=false;bot.think=1.2;ok=true;logJudge(bot.name+' se met à genoux.',false,'move');
  }else if(action==='s_asseoir'){
    milaPrepareAction(bot);bot.posture='assis';bot.task='posture';bot.mode='idle';bot.moving=false;bot.think=1.2;ok=true;logJudge(bot.name+' s’assoit.',false,'move');
  }else if(action==='se_coucher'){
    milaPrepareAction(bot);bot.posture='couche';bot.task='posture';bot.mode='idle';bot.moving=false;bot.think=1.4;ok=true;logJudge(bot.name+' s’allonge au sol.',false,'move');
  }else if(action==='faire_le_mort'){
    milaPrepareAction(bot);bot.posture='mort';bot.task='playdead';bot.playingDead=true;bot.mode='idle';bot.moving=false;bot.think=3.2;ok=true;logJudge(bot.name+' se fige, ferme les yeux et fait le mort.',true,'move');
  }else if(action==='se_relever'){
    if(bot.mode==='dead'||!bot.alive)return false;
    bot.posture='debout';bot.playingDead=false;if(bot.task==='playdead'||bot.task==='posture')bot.task='patrol';bot.mode='idle';bot.moving=false;bot.think=.4;ok=true;logJudge(bot.name+' se relève.',false,'move');
  }else if(action==='ramper'){
    milaPrepareAction(bot);bot.posture='rampe';bot.task='crawl';bot.mode='idle';bot.moving=false;bot.think=1.2;ok=true;logJudge(bot.name+' se met à ramper au ras du sol.',false,'move');
  }
  if(ok){bot.aiBusy=false;milaEmitDecisionSay(bot,r);return true;}
  return false;
}
const aiApplyDecisionP12=aiApplyDecision;
aiApplyDecision=function(bot,r){
  const act=String(r&&r.action||'').toLowerCase();
  const handled=['aller','marcher','explorer','toucher_feu','sauter','grimper','descendre','monter_radeau','naviguer','nager','frapper','attaquer','combattre','se_battre','s_agenouiller','s_asseoir','se_coucher','faire_le_mort','se_relever','ramper'];
  if(handled.includes(act)){
    if(r&&r.adversaire&&bot.heardPlayer)bot.heardPlayer=null;
    if(milaExecuteBodyAction(bot,act,{},r))return;
    aiApplyDecisionP12(bot,Object.assign({},r,{action:'patrouiller',lieu:'camp'}));return;
  }
  return aiApplyDecisionP12(bot,r);
};
const statusLabelP12=statusLabel;
statusLabel=function(bot){
  if(!bot.alive)return 'INACTIF';
  if(bot.burn>.18)return 'BRÛLE';
  if(bot.task==='playdead'||(bot.posture==='mort'&&bot.alive))return 'FAIT LE MORT';
  if(bot.posture==='couche')return 'AU SOL';
  if(bot.posture==='agenouille')return 'À GENOUX';
  if(bot.posture==='assis')return 'ASSIS';
  if(bot.posture==='rampe')return 'RAMPE';
  if(bot.task==='fight')return 'COMBAT';
  if(bot.task==='jump')return 'SAUTE';
  if(bot.task==='climb')return bot.mode==='use'?'GRIMPE':'VERS LA PAROI';
  if(bot.task==='descend')return 'REDESCEND';
  if(bot.task==='board')return bot.mode==='use'?'MONTE SUR LE RADEAU':'VERS LE RADEAU';
  if(bot.task==='navigate')return 'NAVIGUE';
  if(bot.task==='swim')return bot.mode==='use'?'SORT DE L’EAU':'NAGE';
  if(bot.task==='perched')return 'EN HAUTEUR';
  if(bot.task==='walk')return 'MARCHE';
  if(bot.mode==='dead'||bot.onRaft&&bot.raftId==='nouveau'&&bot.task==='raft')return bot.onRaft&&bot.raftId==='nouveau'?'SUR LE RADEAU':'INACTIF';
  return statusLabelP12(bot);
};
const thoughtForP12=thoughtFor;
thoughtFor=function(bot){
  if(!bot.alive)return thoughtForP12(bot);
  if(bot.id==='twin'&&humanControl)return 'LVS0 agit à travers ce corps.';
  if(bot.burn>.18)return 'Le feu me dévore la peau ! Je brûle, ça hurle dans tout mon corps !';
  if(bot.task==='playdead'||(bot.posture==='mort'&&bot.alive))return 'Je retiens mon souffle. Qu’ils me croient mort…';
  if(bot.task==='fight')return 'Je frappe pour survivre. Chaque coup est réel.';
  if(bot.task==='climb'&&bot.mode==='use')return 'Mes doigts glissent sur la roche. Ne pas regarder en bas.';
  if(bot.task==='jump')return 'Je saute. Retomber peut casser quelque chose.';
  if(bot.posture==='couche')return 'Le sol est dur contre mon corps. Je reprends mon souffle.';
  if(bot.posture==='agenouille'||bot.posture==='assis')return 'Mes jambes tremblent. Je baisse mon corps un instant.';
  if(bot.onRaft&&bot.raftId==='nouveau')return bot.task==='navigate'?'Le radeau file sur l’eau. Je sens chaque vague.':'Le pont tangue sous mes pieds. Au moins, l’eau ne m’atteint pas.';
  return thoughtForP12(bot);
};
const aiWorldStateP12=aiWorldState;
aiWorldState=function(bot){
  const s=aiWorldStateP12(bot);
  const others=[botGPT,botGrok,botTwin].filter(b=>b!==bot);
  s.presences_proches=others.map(b=>({nom:b.name,id:b.id,statut:b.alive?statusLabel(b):'mort',distance_metres:Math.round(Math.hypot(b.x-bot.x,b.z-bot.z)*10)/10,sante:b.alive?Math.round(b.health):0,posture:b.posture||'debout',controle:b.id==='twin'&&humanControl?'LVS0 (humain) incrusté dans ce corps':b.id==='twin'?'Twin, présence autonome':'autonome'}));
  if(bot.id!=='twin'&&botTwin.alive)s.presence_humaine_incrustee={nom:humanControl?'LVS0':'Twin',corps:'le robot Twin',distance_metres:Math.round(Math.hypot(botTwin.x-bot.x,Math.hypot(botTwin.z-bot.z))*10)/10,note:humanControl?'LVS0 pilote ce corps, peut te parler, agir avec toi ou te combattre.':'Twin est une présence alliée autonome dans un corps, peut agir avec toi ou te combattre.'};
  if(bot.heardPlayer&&sim.time-bot.heardPlayer.at<20)s.dernier_message_de_LVS0={auteur:bot.heardPlayer.auteur,texte:bot.heardPlayer.texte,conseil:'Réponds-lui directement dans le champ say.'};
  s.posture_actuelle=bot.posture||'debout';
  s.dangers_physiques=[{type:'feu',description:'flammes vives : brûlure intense et mort possible si tu entres dedans',x:staticWorld.fire.x,z:staticWorld.fire.z,distance_metres:Math.round(Math.hypot(bot.x-staticWorld.fire.x,bot.z-staticWorld.fire.z)*10)/10},{type:'chute',description:'sauter vers le bas ou grimper puis retomber blesse réellement'},{type:'noyade',description:'la mer profonde noie un corps qui n’est pas sur le radeau'}];
  s.postures_possibles=['debout','agenouille','assis','couche','faire_le_mort','ramper'];s.mouvements_possibles=['aller','explorer','sauter','grimper','descendre','nager','monter_radeau','naviguer'];s.combat_possible='frapper avec les poings ou l’outil le plus dangereux tenu';
  const extra=['aller','explorer','sauter','grimper','descendre','nager','frapper','s_agenouiller','s_asseoir','se_coucher','faire_le_mort','se_relever','ramper'];
  if(bot.onRaft&&bot.raftId==='nouveau')extra.push('naviguer','descendre');
  if(milaBuilt.radeau)extra.push('monter_radeau');
  s.actions_possibles=Array.from(new Set([...(s.actions_possibles||[]),...extra]));
  return s;
};
function milaTickClimbAnim(bot,dt){
  if(!bot.alive)return;
  if(bot.task==='climb'&&bot.mode==='use'){
    if(!bot._climbDurSet){bot.climbDur=Math.max(.2,bot.actionT);bot._climbDurSet=true;}
    const p=clamp(1-bot.actionT/Math.max(.2,bot.climbDur),0,1);bot.climbOffset=bot.climbHeight*Math.sin(p*Math.PI/2);bot.moving=true;
  }else if(bot.task==='descend'&&bot.mode==='use'){
    const p=clamp(bot.actionT/Math.max(.2,bot.climbDur||2.6),0,1);bot.climbOffset=(bot._descendStart||bot.climbHeight||0)*p;bot.moving=true;
  }
}
function milaTickTwinNeeds(bot,dt){
  if(!bot.alive)return;
  const resting=bot.posture==='couche'||bot.posture==='assis'||bot.task==='playdead';
  const moving=bot.moving&&bot.mode==='go';
  const hd=resting?.22:(moving?.86:.72),td=resting?.32:(moving?1.08:.94),ed=resting?0:(moving?.78:.46);
  bot.hunger=Math.max(0,bot.hunger-dt*hd);bot.thirst=Math.max(0,bot.thirst-dt*td);
  if(!resting)bot.energy=Math.max(0,bot.energy-dt*ed);else bot.energy=Math.min(100,bot.energy+dt*3.4);
  if(bot.task==='swim'&&bot.mode==='go')bot.energy=Math.max(0,bot.energy-dt*1.8);
  if(bot.posture==='rampe')bot.energy=Math.max(0,bot.energy-dt*.4);
  let dmg=0,cause='',label='';
  if(bot.thirst<=0&&1.65>dmg){dmg=1.65;cause='soif';label='déshydratation';}
  if(bot.hunger<=0&&1.05>dmg){dmg=1.05;cause='faim';label='famine';}
  if(bot.energy<=0&&dmg<.72){dmg=.72;cause='effondrement';label='épuisement total';}
  if(dmg>0)milaApplyInjury(bot,dt*dmg,cause,label,18);
  if(bot.health<=0)return;
  const s=milaSensors(bot);
  if(s.douleur>=52&&!bot._painLogged){bot._painLogged=true;logJudge(bot.name+' ressent une douleur '+(s.douleur>=75?'insoutenable':'forte')+' : '+s.soif_texte+'.',true,'pain');}
  if(s.douleur<38)bot._painLogged=false;
}
function milaTickTwinHumanMove(dt){
  // Le déplacement manuel est appliqué dans updateCamera ; ici on gère uniquement les actions.
}
function milaTickBodyTask(bot,dt){
  if(!bot.alive)return;
  if(bot.task==='jump'){return;}
  if(bot.task==='fight'){return;}
  if(bot.mode==='go'){
    if(bot.task==='free'){bot.mode='idle';return;}
    const st=STATIONS[bot.target]||STATIONS.camp;
    const dx=st.x-bot.x,dz=st.z-bot.z,dist=Math.hypot(dx,dz);
    if(dist<.36){bot.mode='use';bot.actionT=milaActionDuration(bot);bot.moving=false;turnToward(bot,st.x+(bot.id==='grok'?.4:-.4),st.z,1);}
    else if(!(humanControl&&bot.id==='twin'&&performance.now()-(milaPlayer.movedAt||0)<70)){
      let ux=dx/dist,uz=dz/dist;if(typeof milaSteerAroundFire==='function'){const av=milaSteerAroundFire(bot,ux,uz);ux=av[0];uz=av[1];}const sp=bot.speed*(bot.energy<22?.72:1)*(bot.health<28?.58:bot.health<50?.82:1);
      bot.x+=ux*sp*dt;bot.z+=uz*sp*dt;bot.moving=true;bot.walk+=sp*dt*2.5;turnToward(bot,st.x,st.z,dt);
    }
  }else if(bot.mode==='use'){
    bot.moving=false;bot.actionT-=dt;
    if(bot.actionT<=0){finishUse(bot);bot.mode='idle';bot.think=bot.id==='twin'&&humanControl?.6:.3+Math.random()*.55;bot.hurting=false;if(!humanControl)aiPrefetchDecision(bot);}
  }else{
    if(!(humanControl&&bot.id==='twin'&&performance.now()-(milaPlayer.movedAt||0)<70))bot.moving=false;
    if(bot.id==='twin'&&humanControl){bot.think=Math.max(.2,bot.think-dt);}
    else{bot.think-=dt;if(bot.think<=0)decide(bot);}
  }
}
const tickSimP12=tickSim;
tickSim=function(rawDt){
  tickSimP12(rawDt);
  if(sim.ended){return;}
  const dt=Math.min(.12,rawDt)*sim.speed;
  if(botTwin.alive){milaTickTwinNeeds(botTwin,dt);milaTickBodyTask(botTwin,dt);}
  for(const b of [botGPT,botGrok,botTwin]){
    if(!b.alive)continue;
    milaTickJump(b,dt);milaTickClimbAnim(b,dt);milaHazards(b,dt);milaTickFight(b,dt);
    if(sim.ended)break;
  }
  milaSyncRaft();
};


/* ============================================================
   MILA — interface du corps : LVS0 prend le contrôle du robot Twin.
   ============================================================ */
function milaPlayerNotice(txt){
  const el=$('p-notice');if(!el)return;el.textContent=txt;clearTimeout(milaPlayerNotice._t);milaPlayerNotice._t=setTimeout(()=>{if(el.textContent===txt)el.textContent='';},3200);
}
function milaShowPlayerBar(on){document.body.classList.toggle('me-on',!!on);}
function milaCostTxt(cost){return Object.keys(cost||{}).map(k=>k+'×'+cost[k]).join(' + ');}
function milaExecutePlayerAction(action,params){
  if(!botTwin.alive){milaPlayerNotice('Ce corps ne répond plus.');return false;}
  const ok=milaExecuteBodyAction(botTwin,action,params||null,null);
  if(!ok)milaPlayerNotice('Action impossible dans cet état.');
  milaRefreshPlayerUI(true);return ok;
}
function milaNearestNodeType(type){
  let best=null,bd=99;for(const n of MILA_NODES){if(type&&n.type!==type)continue;if(n.amount<=0)continue;const d=Math.hypot(n.x-botTwin.x,n.z-botTwin.z);if(d<bd){bd=d;best=n;}}
  return best;
}
function milaOpenMenu(items){
  const menu=$('p-menu');if(!menu)return;menu.innerHTML='';menu.classList.add('on');
  for(const it of items){
    const btn=document.createElement('button');btn.type='button';btn.textContent=it.label;btn.disabled=!!it.disabled&&it.disabled!== 'soft';if(it.title)btn.title=it.title;
    btn.addEventListener('click',()=>{menu.classList.remove('on');if(it.onClick)it.onClick();});
    menu.appendChild(btn);
  }
  if(!items.length){const s=document.createElement('span');s.className='p-empty';s.textContent='Aucune option disponible pour le moment.';menu.appendChild(s);}
}
function milaPlayerAttack(){
  if(!botTwin.alive)return;
  const list=milaLivingOthers(botTwin);if(!list.length){milaPlayerNotice('Personne autour de vous.');return;}
  let best=null,bd=1e9;for(const b of list){const d=Math.hypot(b.x-botTwin.x,b.z-botTwin.z);if(d<bd){bd=d;best=b;}}
  if(!best)return;
  if(bd>2.15){milaPlayerNotice('Trop loin : approchez-vous à moins de deux mètres pour frapper.');return;}
  if(botTwin.climbOffset>0)milaDropFromClimb(botTwin);
  if(milaStrike(botTwin,best)){milaPlayerNotice('Vous frappez '+best.name+' avec '+ (milaBestWeapon(botTwin)==='poing'?'vos poings':'votre '+milaBestWeapon(botTwin))+' !');milaRefreshPlayerUI(true);}
}
function milaPlayerNearestGather(){
  let best=null,bd=4.5;for(const n of MILA_NODES){if(n.amount<=0)continue;const d=Math.hypot(n.x-botTwin.x,n.z-botTwin.z);if(d<bd){bd=d;best=n;}}
  if(!best){milaPlayerNotice('Aucune ressource à portée immédiate.');return;}
  const type=best.type;if(type==='bois'&&botTwin.tools.hache)milaExecutePlayerAction('couper',{cible:'bois'});else if((type==='fibre'||type==='noix')&&botTwin.tools.couteau)milaExecutePlayerAction('couper',{cible:type});else milaExecutePlayerAction('ramasser',{cible:type});
}
function milaPlayerSpeak(text){
  text=String(text||'').trim();if(!text)return;if(text.length>180)text=text.slice(0,179)+'…';
  if(!botTwin.alive){milaPlayerNotice('Ce corps est mort : impossible de parler.');return;}
  milaPlayer.lastWords={auteur:'LVS0',texte:text,at:sim.time};
  logJudge('LVS0, depuis le corps de Twin : « '+text+' »',true,'social');
  queueSpeech('twin',text,Math.max(2200,1700+text.length*38),0);lastUserAsk=performance.now()-2600;
  for(const b of [botGPT,botGrok]){
    if(!b.alive)continue;const d=Math.hypot(b.x-botTwin.x,b.z-botTwin.z);if(d>15)continue;
    b.heardPlayer={auteur:'LVS0',texte:text,at:sim.time};
    if(aiLive.next[b.id])delete aiLive.next[b.id];
    if(b.mode==='idle'&&b.task!=='fight')b.think=Math.min(b.think==null?.2:b.think,.12);
    aiPrefetchDecision(b);
  }
}
function milaToggleControl(on){
  if(on===undefined)on=!humanControl;
  if(on&&!botTwin.alive){milaPlayerNotice('Ce corps a été détruit. Les agents continuent sans lui.');return;}
  humanControl=!!on;milaPlayer.control=humanControl;
  const btn=$('btn-me');if(btn){btn.classList.toggle('on',humanControl);btn.textContent=humanControl?'QUITTER':'MOI';}
  if(humanControl){
    botTwin.mode='idle';botTwin.task='patrol';botTwin.think=3;botTwin.aiBusy=false;botTwin.posture=botTwin.posture==='mort'?'debout':botTwin.posture;
    cam.yaw=Math.PI-botTwin.yaw;cam.pitch=-.16;cam.vx=cam.vy=cam.vz=0;
    milaShowPlayerBar(true);milaPlayerNotice('Vous habitez le corps de Twin. ZQSD/WASD pour marcher, glisser pour viser, Espace pour sauter, F pour frapper.');
    logJudge('LVS0 prend le contrôle du corps de Twin et s’incruste parmi les agents.',true,'social');
  }else{
    milaShowPlayerBar(false);botTwin.think=.25;botTwin.mode='idle';botTwin.task='patrol';
    try{const m=$('p-menu');if(m)m.classList.remove('on');}catch(e){}
    logJudge('LVS0 rend le corps de Twin à son pilote autonome.',false,'social');
  }
  milaRefreshPlayerUI(true);
}
function milaPlayerTargetOfNearest(){
  const list=milaLivingOthers(botTwin).slice().sort((a,b)=>Math.hypot(a.x-botTwin.x,a.z-botTwin.z)-Math.hypot(b.x-botTwin.x,b.z-botTwin.z));return list[0]||null;
}
function milaBuildPlayerUI(){
  const bar=$('milabar');
  if(bar&&!$('btn-me')){
    const b=document.createElement('button');b.type='button';b.id='btn-me';b.textContent='MOI';b.title='Prendre le corps de Twin ou le quitter';
    bar.appendChild(b);b.addEventListener('click',()=>milaToggleControl());
  }
  if(!$('playerbar')){
    const pb=document.createElement('div');pb.id='playerbar';
    pb.innerHTML='<div class="pb-head"><span class="pb-title">CORPS DE TWIN <i>— LVS0</i></span><span id="p-stats"></span><span id="p-thought"></span></div><div id="p-inv"></div><div class="pb-row" id="p-actions"></div><div id="p-menu"></div><div class="pb-say"><input id="p-say" maxlength="180" autocomplete="off" placeholder="Parler aux agents…"><button type="button" id="p-send">PARLER</button></div><div id="p-notice"></div>';
    document.body.appendChild(pb);
    const acts=[
      ['RAMASSER','ramasser','Ramasser la ressource la plus proche ou choisir'],['COUPER','couper','Couper du bois ou des fibres avec un outil'],
      ['PÊCHER','pecher','Pêcher avec une lance'],['BOIRE','boire','Aller boire à la réserve'],['MANGER','manger','Aller manger'],['REPOSER','se_reposer','Se reposer'],['FABRIQUER','fabriquer','Fabriquer un outil'],['CONSTRUIRE','construire','Construire un ouvrage, dont le radeau'],
      ['SAUTER','sauter','Sauter dans la direction du regard'],['FRAPPER','frapper','Frapper un adversaire à portée'],['GRIMPER','grimper','Grimper rocher, palmier ou falaise'],['DESCENDRE','descendre','Redescendre ou quitter le radeau'],['NAGER','nager','Nager vers la plage'],['MONTER','monter_radeau','Monter sur le radeau construit'],['NAVIGUER','naviguer','Naviguer avec le radeau'],
      ['À GENOUX','s_agenouiller','Se mettre à genoux'],['ASSIS','s_asseoir','S’asseoir'],['ALLONGÉ','se_coucher','Se coucher au sol'],['FAIRE LE MORT','faire_le_mort','Faire le mort'],['RELEVER','se_relever','Se relever'],['RAMPER','ramper','Ramper au sol']
    ];
    const row=$('p-actions');
    for(const [label,act,title] of acts){
      const b=document.createElement('button');b.type='button';b.dataset.act=act;b.textContent=label;b.title=title;row.appendChild(b);
      b.addEventListener('click',()=>milaPlayerClickAction(act));
    }
    $('p-send').addEventListener('click',()=>{const inp=$('p-say');const v=inp.value;inp.value='';milaPlayerSpeak(v);inp.focus();});
    $('p-say').addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();$('p-send').click();}e.stopPropagation();});
  }
  if(!document.querySelector('.twin-thought')){
    const el=document.createElement('div');el.className='thought twin-thought';el.style.setProperty('--accent','#ffb46a');
    el.innerHTML='<span class="thlabel">TWIN</span><span class="thtxt"></span>';document.body.appendChild(el);milaTwinThoughtEl=el;
  }
}
let milaTwinThoughtEl=null;
function milaPlayerClickAction(act){
  if(!botTwin.alive){milaPlayerNotice('Ce corps ne répond plus.');return;}
  const menu=$('p-menu');if(menu)menu.classList.remove('on');
  if(act==='ramasser'){
    milaOpenMenu(MILA_NODES.filter(n=>n.type!=='poisson'&&n.amount>0).map(n=>{const d=Math.hypot(n.x-botTwin.x,n.z-botTwin.z);return {label:n.type.toUpperCase()+' · '+n.label+' ('+d.toFixed(1)+' m, reste '+n.amount+')',onClick:()=>milaExecutePlayerAction('ramasser',{cible:n.type})};}));
  }else if(act==='couper'){
    const opts=[{type:'bois',tool:'hache',label:'BOIS · branches mortes (hache)'},{type:'fibre',tool:'couteau',label:'FIBRE · roseaux (couteau)'},{type:'noix',tool:'couteau',label:'NOIX · cocos (couteau)'}];
    milaOpenMenu(opts.map(o=>({label:o.label+(botTwin.tools[o.tool]?'':' — outil manquant'),disabled:!botTwin.tools[o.tool],onClick:()=>{if(!botTwin.tools[o.tool])milaPlayerNotice('Il faut d’abord fabriquer : '+o.tool+'.');else milaExecutePlayerAction('couper',{cible:o.type});}})));
  }else if(act==='pecher'){
    if(!botTwin.tools.lance)milaPlayerNotice('Il faut fabriquer une lance pour pêcher.');else milaExecutePlayerAction('pecher',{});
  }else if(act==='fabriquer'){
    const items=Object.values(MILA_RECIPES).filter(r=>r.type==='outil'&&!botTwin.tools[r.id]);
    milaOpenMenu(items.map(r=>{const can=milaCanAfford(botTwin,r);return {label:r.nom.toUpperCase()+' · '+milaCostTxt(r.cost)+(can?'':' — matériaux manquants'),disabled:!can,title:r.desc,onClick:()=>{if(!milaCanAfford(botTwin,r))milaPlayerNotice('Matériaux insuffisants pour '+r.nom+'.');else milaExecutePlayerAction('fabriquer',{objet:r.id,cible:r.id});}};}));
  }else if(act==='construire'){
    const items=Object.values(MILA_RECIPES).filter(r=>r.type==='construction'&&!milaBuilt[r.id]);
    milaOpenMenu(items.map(r=>{const can=milaCanAfford(botTwin,r);return {label:r.nom.toUpperCase()+' · '+milaCostTxt(r.cost)+(can?'':' — matériaux manquants'),disabled:!can,title:r.desc,onClick:()=>{if(!milaCanAfford(botTwin,r))milaPlayerNotice('Matériaux insuffisants pour '+r.nom+'.');else milaExecutePlayerAction('construire',{objet:r.id});}};}));
  }else if(act==='grimper'){
    milaOpenMenu(Object.keys(MILA_CLIMBS).map(k=>{const c=MILA_CLIMBS[k];const d=Math.hypot(c.x-botTwin.x,c.z-botTwin.z);return {label:k.toUpperCase()+' · '+c.height.toFixed(1)+' m ('+d.toFixed(1)+' m)',onClick:()=>{const ok=milaExecuteBodyAction(botTwin,'grimper',{site:k},null);if(!ok)milaPlayerNotice('Impossible de grimper ici.');}};}));
  }else if(act==='naviguer'){
    if(!milaBuilt.radeau||!botTwin.onRaft||botTwin.raftId!=='nouveau'){milaPlayerNotice('Montez d’abord sur le radeau construit.');return;}
    milaOpenMenu(Object.keys(MILA_NAV).map(k=>({label:MILA_NAV[k].label.toUpperCase(),onClick:()=>{const ok=milaExecuteBodyAction(botTwin,'naviguer',{destination:k},null);if(!ok)milaPlayerNotice('Le radeau ne peut pas partir d’ici.');}})));
  }else if(act==='frapper'){
    milaPlayerAttack();
  }else if(act==='monter_radeau'){
    if(milaStartBoard(botTwin))milaPlayerNotice('Vous allez monter sur le radeau.');else milaPlayerNotice('Aucun radeau terminé : il faut d’abord le construire.');
  }else if(act==='sauter'){
    if(!milaStartJump(botTwin))milaPlayerNotice('Impossible de sauter maintenant.');
  }else milaExecutePlayerAction(act,{});
}
function milaRefreshPlayerUI(force){
  const now=performance.now();if(!force&&now-(milaRefreshPlayerUI._at||0)<280)return;milaRefreshPlayerUI._at=now;
  const stats=$('p-stats');if(!stats)return;
  if(!botTwin.alive){stats.textContent='CORPS DÉTRUIT';}
  else{
    const s=milaSensors(botTwin);
    stats.innerHTML='SANTÉ <b>'+Math.round(botTwin.health)+'</b> · FAIM <b>'+Math.round(botTwin.hunger)+'</b> · SOIF <b>'+Math.round(botTwin.thirst)+'</b> · ÉNERGIE <b>'+Math.round(botTwin.energy)+'</b> · DOULEUR <b>'+s.douleur+'</b>';
  }
  const inv=$('p-inv');if(inv){const it=[];for(const k of MILA_KEYS)if(botTwin.inv&&botTwin.inv[k]>0)it.push(k+' '+botTwin.inv[k]);const tl=[];for(const k of MILA_TOOL_KEYS)if(botTwin.tools&&botTwin.tools[k])tl.push(k);inv.textContent='SAC · '+(it.length?it.join(' · '):'vide')+(tl.length?'  |  OUTILS · '+tl.join(', '):'')+'  |  '+statusLabel(botTwin);}
  const th=$('p-thought');if(th){th.textContent=humanControl?(botTwin.health<22?'Vous ressentez une douleur atroce.':botTwin.burn>.18?'Vous brûlez !':''):('PENSÉE DE TWIN · '+thoughtFor(botTwin));}
}
const updateThoughtsOriginal=updateThoughts;
updateThoughts=function(){
  updateThoughtsOriginal();
  const el=milaTwinThoughtEl;if(!el)return;
  const visible=botTwin.alive&&!humanControl&&Math.hypot(cam.x-botTwin.x,cam.z-botTwin.z)<40;
  if(!visible){el.classList.remove('on');return;}
  const h=robotHeadPos(botTwin);h[1]+=.56;const p=m4project(viewProjCur,h);if(p[2]<=.02){el.classList.remove('on');return;}
  const sx=clamp((p[0]*.5+.5)*innerWidth,112,innerWidth-112),sy=clamp((-p[1]*.5+.5)*innerHeight,88,innerHeight-88);
  el.style.transform='translate('+Math.round(sx)+'px,'+Math.round(sy)+'px) translate(-50%,-100%)';
  const txt=thoughtFor(botTwin);if(el._txt!==txt){el._txt=txt;el.querySelector('.thtxt').textContent=txt;}el.classList.add('on');
};
const updateCameraP12=updateCamera;
updateCamera=function(dt){
  if(!humanControl||!botTwin.alive){return updateCameraP12(dt);}
  let f=0,r=0;if(keys.KeyW||keys.KeyZ||keys.ArrowUp)f+=1;if(keys.KeyS||keys.ArrowDown)f-=1;if(keys.KeyD||keys.ArrowRight)r+=1;if(keys.KeyA||keys.KeyQ||keys.ArrowLeft)r-=1;
  const locked=botTwin.posture==='couche'||botTwin.posture==='assis'||botTwin.posture==='mort'||botTwin.task==='playdead';
  const onRaft=botTwin.onRaft&&botTwin.raftId==='nouveau';
  if(locked&&(f||r)){milaPlayerNotice('Relevez-vous d’abord avec RELEVER.');f=0;r=0;}
  if(onRaft&&(f||r)){milaPlayerNotice('Utilisez NAVIGUER pour déplacer le radeau.');f=0;r=0;}
  if(f||r){
    const len=Math.hypot(f,r);if(len>1){f/=len;r/=len;}
    const sy=Math.sin(cam.yaw),cy=Math.cos(cam.yaw);let dx=sy*f+cy*r,dz=-cy*f+sy*r;
    const sprint=keys.ShiftLeft||keys.ShiftRight;let speed=2.25*(sprint?1.58:1)*(botTwin.posture==='rampe'?.42:1);
    if(botTwin.health<30)speed*=.67;if(botTwin.energy<18)speed*=.77;
    botTwin.x+=dx*speed*dt;botTwin.z+=dz*speed*dt;botTwin.yaw=Math.atan2(dx,dz);botTwin.moving=true;botTwin.walk+=speed*dt*2.5;
    if(botTwin.climbOffset>0)milaDropFromClimb(botTwin);
    if(botTwin.task!=='fight'&&botTwin.task!=='jump'){if(botTwin.mode!=='idle'||!(botTwin.task==='free'||botTwin.task==='crawl')){botTwin.mode='idle';botTwin.task=botTwin.posture==='rampe'?'crawl':'free';botTwin.aiBusy=false;}}
    botTwin.think=2.5;milaPlayer.movedAt=performance.now();
    const cx=botTwin.x-ISL.cx,cz=botTwin.z-ISL.cz,rr=Math.hypot(cx,cz);if(rr>44){botTwin.x=ISL.cx+cx/rr*44;botTwin.z=ISL.cz+cz/rr*44;}
  }
  const dist=4.35,cp=Math.cos(cam.pitch);
  const ty=robotBaseY(botTwin)+1.18;
  cam.x=botTwin.x-Math.sin(cam.yaw)*cp*dist;
  cam.z=botTwin.z+Math.cos(cam.yaw)*cp*dist;
  cam.y=ty-Math.sin(cam.pitch)*dist;
  const minY=Math.max(terrainHeight(cam.x,cam.z)+1.0,.9);if(cam.y<minY)cam.y=minY;
  cam.vx=cam.vy=cam.vz=0;
};
window.addEventListener('keydown',e=>{
  if(!humanControl||!botTwin.alive)return;
  const tag=(e.target&&e.target.tagName)||'';if(tag==='INPUT'||tag==='TEXTAREA')return;
  if(e.code==='Space'&&!e.repeat){e.preventDefault();milaStartJump(botTwin);}
  else if(e.code==='KeyF'&&!e.repeat){e.preventDefault();milaPlayerAttack();}
  else if(e.code==='KeyE'&&!e.repeat){e.preventDefault();milaPlayerNearestGather();}
});
const milaTickWorldP12=milaTickWorld;
milaTickWorld=function(dt){milaTickWorldP12(dt);milaRefreshPlayerUI(false);};
milaBuildPlayerUI();milaRefreshPlayerUI(true);
aiBadge();
