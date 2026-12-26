#include "support.hpp"
using std::cout;
using std::endl;
using Zed=__int128;
constexpr int Jtop=410000;
constexpr U numerator=T*U(J)*J*J;
constexpr U threshold=T*604/(10*J);
U lv[Jtop+30];
double gain=.00055,ex=.065,vpref=7.3,ratio=1.12,taper=.725,rise=.29,shift=.0035,edge=2,post=0;
double tweak[68]{};
Id n=0,n0=0,countPanels=0,countRuns=0,restarts=0,warnings=0;
U largestFlat=0,largestRise=0,largestC=0,largestTall=0,minFit=Q;
int toplim=520,silent=0,thin=0,mode=0;
std::string tag="e";
double gap(Id n){
 double u=std::clamp(log(n/4443774.)*8.,0.,66.99);
 int j=int(u);
 double t=double(n)/M;
 return max(.00137*pow(t,taper),gain*pow(t,ex)*exp(tweak[j]*(1+j-u)+tweak[j+1]*(u-j)));
}
double pseudo(Id t){
 Id x=t;
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return double((x^(x>>31))>>11)*0x1p-53;
}
double vq(U t){return double(t)/double(Q);}
U ceildiv(U v,U d){return (v+d-1)/d;}
int bin(U h){
 assert(h>threshold&&h<=T);
 int j=int(J*cbrt(double(T)/double(h)));
 while(h>lv[j])--j;
 while(h<=lv[j+1])++j;
 return j;
}
struct Event {
 Zed k=0,z=0,x=0;
 void add(Zed a,Zed b,Zed c){k+=a;z+=b;x+=c;}
 void add(const Event& t){k+=t.k;z+=t.z;x+=t.x;}
};

unsigned bits(U x);
constexpr U Eunit=U(1)<<36;
U qu(U x){return ceildiv(x,Eunit);}
U pack(std::initializer_list<std::pair<U,int>> l){
  U h=0;int a=0;
  for(auto [u,n]:l){
    if(bits(u)>n){std::cerr<<"field "<<decimal(u)<<" bit "<<bits(u)<<" > "<<n<<" @offset "<<a<<std::endl;abort();}
    h|=u<<a;a+=n;assert(a<=128);
  }
  return h;
}
U field(Side x){return pack({{x.lo,80},{x.hi-x.lo,48}});}
U jet(Id j,U u,U k,U c){return pack({{j,19},{u,28},{k,41},{c,39}});}
struct Sink {
 std::ofstream stream;
 std::string name;
 Id n=0;
 U a[24]{};
 int k=0;
 Sink(const char* id):stream(std::string("m_")+id,std::ios::binary),name(id){}
 void write(std::initializer_list<U> l) {
    if(!k)k=int(l.size());
    assert(k==l.size());
    int i=0;for(auto v:l){a[i]=max(a[i],v);++i;}
    stream.write((char*)l.begin(),k*16);
    if(!stream)abort();
    ++n;
 }
 ~Sink(){
   cout<<name<<" count "<<n<<" max bits";
   for(int i=0;i<k;++i)cout<<" "<<bits(a[i]);cout<<endl;
 }
};
Sink bills("waste"),cuts[2]={"cut0","cut1"};
Sink lines[4]={"line00","line01","line10","line11"};
Sink panels("panel"),tops("top"),lefts("left"),tops2("bulk"),loose("stops");
struct Receipt {
 U left=0,right=0,extra=0;
 bool ramp=false;
};
Receipt note;
void emitCut(Id a,Side H,Side W,bool last){
 Side z=reciprocal(a),y=reciprocal(a+1);
 if(!(W.lo>=z.hi&&H.lo>=y.hi)){
    std::cerr<<"unsafe "<<a<<" x "<<decimal(W.lo)<<"/"<<decimal(z.hi)<<" y "<<decimal(H.lo)<<"/"<<decimal(y.hi)<<std::endl;
    abort();
 }
 auto b=ordered(H-y,z);
 auto l=last?ordered(H,W-z): Box{H,W-z};
 cuts[last].write({field(H),field(W),a,z.lo,y.lo,field(b.h),field(b.w),field(l.h),field(l.w)});
}
void emitLine(Id a,Id m,Side H,Side W,Side use,bool last,U lo,U hi) {
 U A=2*Q*m/(2*a+m-1);
 auto b=last?ordered(H,W-use): Box{H,W-use};
 lines[int(last)*2+int(note.ramp)].write({field(H),field(W),
   pack({{a,33},{m,20},{A,75}}),pack({{use.lo-A,52},{use.hi-A-1,52}}),
   pack({{Q/a+1,59},{note.extra,67}}),pack({{lo,48},{hi,48}}),
   note.left,note.right,field(b.h),field(b.w)});
}
void preLines(){
  std::ifstream f("pre_rows",std::ios::binary);
  U a[6];
  while(f.read((char*)a,sizeof a)){
    Side H={a[2],a[3]},W={a[4],a[5]};
    for(Id j=0;j<a[1];++j){
       emitCut(a[0]+j,H,W,j+1==a[1]);
       W=W-reciprocal(a[0]+j);
    }
  }
}
constexpr int NC=7;
struct Cost{
  Event es[Jtop+20];
  U R=0,S=0,W=0,extra=0,limit=0;
  Id families=0,terms=0,flat=0,aux=0,shorts=0,ramps=0,act=0,winrange[12]{};
  void range(int a,int b,Zed k,Zed z,Zed x){
    if(a>b)return;
    assert(a>=J-15 && b<Jtop);
    es[a].add(k,z,x); es[b+1].add(-k,-z,-x);
  }
  void invoice(U u,U v){R=add(R,u);S=add(S,v);}
  void waste(Side h,Side w){
    U x=min(h.hi,w.hi),y=max(h.hi,w.hi);
    U r=mul(ceildiv(x,T),y);
    assert(h.hi<=w.hi);
    bills.write({field(h),field(w),ceildiv(x,T)});
    invoice(r,x);extra=add(extra,r);++aux;
  }
  void cover(Id m,U w,U wmin,U lo,U hi,U coeff){
    assert(lo>threshold&&hi<=T&&hi>=lo&&hi<=wmin&&w>=wmin);
    int a=bin(hi),b=bin(lo);
    U width=mul(m,w),height=mul(m,hi);
    U simple=height+ceildiv(mul(width,60),a);
    U credit=(wmin/hi)*lv[b+20];
    assert(w>=credit);
    U prec=mul(m,max(w-credit,hi));
    U payment=(mode==1?min(simple,prec):simple);
    invoice(payment,height);
    limit=add(limit,min(simple,prec));
    W=add(W,width);++families;terms+=m;
    ++winrange[min(11,int(log2(b-a+1)))];
    if(b-a<=thin||m==1){
      note={jet(a,qu(width),qu(width),0),jet(b,qu(width),0,0),simple-height,false};
      width=qu(width)*Eunit;
      ++flat;
      range(a-15,b,wide(width),0,0);largestFlat=max(largestFlat,width);
    }else{
      Zed s=coeff;
      Zed u=qu(w)*Eunit;
      Zed kh=qu(s*hi)*Eunit,dl=s*lo/Eunit*Eunit;
      note={jet(a,qu(w),qu(w)+qu(kh),s),jet(b,qu(w),dl/Eunit,s),simple-height,true};
      ++ramps;if(a+16>b)++shorts;
      range(a-15,min(a,b-16),u+kh,0,-s);
      range(max(a-15,b-15),a,u+kh-dl,0,0);
      largestRise=max(largestRise,w+mul(coeff,hi));largestC=max(largestC,coeff);
      range(a+1,b-16,u,s,-s);
      range(max(a+1,b-15),b,u-dl,s,0);
    }
  }
  static Zed wide(U x){return (Zed)x;}
} cost[NC];
Side bounds(Id a,Id d,Id m) {
  assert(a>0&&m>0);
  Id b=a+(m-1)*d;
  if(m==1)return reciprocal(a);
  return {m*(2*Q/(a+b)),ceildiv(m*(Q/a+1+Q/b+1),2)};
}
Side sharp(Id a,Id d,Id m){
 Id b=a+(m-1)*d;
 U A=2*Q*m/(a+b);
 U D=U(d)*d*(U(m)*m-1);
 return {A+mul(D,A)/(3*U(a+b)*(a+b)),A+1+ceildiv(mul(D,A+1),12*U(a)*b)};
}
unsigned bits(U x){
 return x>>64?64+std::bit_width(Id(x>>64)):std::bit_width(Id(x));
}
struct Free {
 Box b;
 bool operator<(const Free& z)const{return b<z.b;}
};
std::vector<Free> heap;
U maxE=0,maxY=0;
Id maxRun=0,extraTop=0,extraAux=0,spanWide=0,earlyDispersal=0;
U tiny=0;
void accept(Box b,int t){
 auto [h,w]=b;
 assert(h.lo<=w.lo&&h.hi<=w.hi);
 if(n<M && h.lo>T && (w.hi*ceildiv(h.hi,T)>tiny)){
   maxE=max({h.hi-h.lo,w.hi-w.lo,maxE});
   maxY=max(maxY,w.hi);
   ++cost[t].act;
   heap.push_back({b});std::push_heap(heap.begin(),heap.end());
 }else if(h.lo>threshold&&h.hi<=T&&h.hi<=w.lo&&post<1){
   cost[t].cover(1,w.hi,w.lo,h.lo,h.hi,0);
 }else {
   cost[t].waste(h,w);
 }
}
Side v,high,high0;
int cols;
void setup(){
 for(int j=J-30;j<Jtop+30;++j)lv[j]=numerator/(U(j)*j*j);
 tiny=U(edge*1e-9*double(Q));
 std::ifstream f("pre_boxes",std::ios::binary);
 auto read=[&](auto &x){return bool(f.read((char*)&x,sizeof x));};
 Box p;
 assert(read(n)&&read(p));n0=n;
 heap.reserve(5300000);
 cols=round(vq(p.h.lo)*1e6/vpref);
 v={p.h.lo/cols,ceildiv(p.h.hi,cols)};
 high0=high=p.w;
 cout<<"Start "<<n<<" columns "<<cols<<" width "<<decimal(v.lo)<<" height "<<decimal(high.lo)<<" "<<decimal(high.hi)<<endl;
 Box b;
 while(read(b))accept(b,0);
}
void panel(double g){
 double f=double(n)/M;
 double u=pseudo(countPanels+1223);
 double gz=max(min(.64*f,g*(.17+u*.76)),f*.00136);
 if(shift>0)gz=max(gz,min(min(.6,exp(-.12-u*1.5))*f,shift*pow(n/2e8,.48)*(.45+.55*u)));
 double dh=min(.97*f-gz,ratio*ratio*g*pow(n/4443774.,rise));
 U pad=U(double(T)*exp(-.44-pseudo(countPanels+134000)*2.07));
 Id r=max(Id(2),Id(sqrt(dh/vq(v.lo))));
 if(vq(high.lo)*n<r+gz){
   r=Id(max(0.,vq(high.lo)*n-gz));
   if(!r){
      loose.write({field(v),field(high)});
      accept(ordered(v,high),4);
      high=high0;--cols;++restarts;
      assert(cols>0);
      return;
   }
 }
 Id c=Id(((v.lo-pad)*n)/Q);
 if(c*r>M-n){c=(M-n)/r;if(!c){r=M-n;c=1;}}
 Id a=n,b=n+r*c;
 assert(c>0&&r>0);
 U y=ceildiv(Q*r,a)+U(gz*double(Q)/a);
 largestTall=max(largestTall,y);
 U x=sharp(a,r,c).hi+pad;
 assert(y<=high.lo&&x<=v.lo);
 U delta=Q/a+1-Q/b;
 assert(delta<=T);
 Side tail=v-point(x);
 panels.write({a,r,c,x,y,field(v),field(high)});
 if(c<Id(toplim)){
   for(Id j=0;j<c;++j){
      Id t=a+j*r;
      Side h=point(y)-bounds(t+1,1,r);
      Side w=reciprocal(t+r-1);
      cost[1].cover(1,w.hi,w.lo,h.lo,h.hi,0);
      tops.write({a,r,c,x,y,j,note.left,note.right,note.extra});
   }
 }else{
   U lo=y-r*(Q/a+1),hi=y-r*(Q/b);
   U C=ceildiv(U(b)*b,U(a)*r*r);
   cost[1].cover(c,Q/a+1,Q/b,lo,hi,C);
   tops2.write({a,r,c,x,y,note.left,note.right,note.extra});
 }
 U wmax=y-(r-1)*(Q/b);
 for(Id i=0;i<r;++i) {
   Side h=point(x)-sharp(a+i,r,c);
   if(h.hi>T||h.lo<=threshold){
     assert(h.hi<=T);cost[2].invoice(wmax,h.hi);++cost[2].aux;cost[2].extra+=wmax;
   }else {
     cost[2].cover(1,wmax,Q/b,h.lo,h.hi,0);
     lefts.write({a,r,c,x,y,i,note.left,note.right,note.extra});
   }
 }
 cost[3].invoice((c+r*r)*delta,(r*r)*delta);
 high=high-point(y);
 n=b;++countPanels;
 accept(ordered(point(y),tail),4);
}
void run(double g){
 auto [H,W]=heap.front().b;
 U d=U(double(Q)*g/n);
 if(H.lo<Q/(n+1)+1+d||W.lo<Q/n+1+d/50){panel(g);return;}
 std::pop_heap(heap.begin(),heap.end());heap.pop_back();++countRuns;
 Id a=n;
 Id m=min(M-a,Id(((W.lo-d/50)*a)/Q));
 assert(m>0);
 maxRun=max(maxRun,m);
 Id end=a+m;
 assert(H.lo>=Q/(a+1)+1);
 Id cutoff=H.hi<=T?end:max(a,min(end,Id(Q/(H.hi-T))));
 while(cutoff>a&&H.hi-Q/cutoff>T)--cutoff;
 if(cutoff>a && H.lo-(Q/(a+1)+1)<=threshold)cutoff=a;
 if(cutoff>a){
   Id e=cutoff;
   U lo=H.lo-Q/(a+1)-1,hi=H.hi-Q/e;
   if(hi>Q/e||hi>T){
     cout<<"bad top "<<a<<" "<<e<<" "<<vq(hi)<<endl;abort();
   }
   if((H.hi-H.lo)*1000ULL>lo)++spanWide;
   cost[6].cover(e-a,Q/a+1,Q/e,lo,hi,ceildiv(U(e)*e,a));
   Side used=sharp(a,1,e-a);
   assert(used.hi<=W.lo);
   emitLine(a,e-a,H,W,used,e==end,lo,hi);
   W=W-used;
 }
 for(Id j=cutoff;j<end;++j){
    emitCut(j,H,W,j+1==end);
    accept(ordered(H-reciprocal(j+1),reciprocal(j)),5);
    ++extraTop;
    if(j==a&&cutoff==a&&H.hi-Q/(a+1)<=T)++earlyDispersal;
    auto w=reciprocal(j);assert(W.lo>=w.hi);W=W-w;
 }
 n=end;
 accept(ordered(H,W),6-1);
}
int search(){
 preLines();
 setup();
 Id next=n*2;
 while(n<M){
   if(n>=next){
     if(!silent)cout<<"n "<<n<<" grids "<<countPanels<<" active "<<heap.size()<<" rows "<<countRuns<<" extra "<<extraTop<<" col "<<cols<<" area "<<(vq(high.lo)+(cols-1)*vq(high0.lo))*vq(v.lo)*n<<endl;
     next*=2;
   }
   if(heap.empty())panel(gap(n));else run(gap(n));
 }
 cout<<"Stopped "<<n<<" P "<<cols<<" "<<decimal(v.lo)<<" "<<decimal(v.hi)<<" "<<decimal(high.lo)<<" "<<decimal(high.hi)<<" area "<<(vq(high.lo)+(cols-1)*vq(high0.lo))*vq(v.lo)*M<<endl;
 cout<<"panels "<<countPanels<<" runs "<<countRuns<<" single "<<extraTop<<" extra "<<earlyDispersal<<" wide "<<spanWide<<" queued "<<heap.size()<<" MaxRun "<<maxRun<<" maxE "<<bits(maxE)<<" maxW "<<bits(maxY)<<endl;
 for(auto B:heap)cost[5].waste(B.b.h,B.b.w);
 U R=0,S=0,P=0;
 for(int i=0;i<NC;++i){
    auto& q=cost[i];R+=q.R;S+=q.S;P+=q.limit+q.extra;
    if(!silent){
      cout<<i<<" act "<<q.act<<" count "<<q.terms<<" aux "<<q.aux<<" W "<<vq(q.W)<<" R "<<vq(q.R)<<" S "<<vq(q.S)<<" auxR "<<vq(q.extra)<<" flat "<<q.flat<<" ramp "<<q.ramps<<" short "<<q.shorts<<" spans";for(auto u:q.winrange)cout<<" "<<u;cout<<endl;
    }
 }
 std::ofstream out("xx"+tag+".bin",std::ios::binary);
 U peak=0;int at=-1;double loss=0,loss2=0,lo=0;
 Event e[NC]{};
 for(int j=J-15;j<Jtop;++j){
    U all=0;
    for(int i=0;i<NC;++i){
       auto& x=e[i];x.add(cost[i].es[j]);
       Zed z=x.k+x.z*lv[j]+x.x*lv[j+16];
       if(z<0){cout<<"negative "<<i<<" "<<j<<endl;abort();}
       U t=U(z)+x.z; // z coefficient uses upward rounding
       all+=t;
       if(!silent){double l=(j+15)*vq(t)/48;out.write((char*)&l,8);}
    }
    U p=all*(j+15);
    if(j>=J){
      if(p>peak){peak=p;at=j;}
      double f=vq(p)/48;
      loss+=max(0.,f-.84)*3./j;
      loss2+=max(0.,f-.87)*3./j;lo+=f*3./j;
    }
 }
 cout<<"R "<<vq(R)<<" refined "<<vq(P+cost[3].R)<<" S "<<vq(S)<<" peak "<<vq(peak)/48<<" index "<<at<<" loss "<<loss<<" "<<loss2<<" integral "<<lo<<" reserve "<<.98-.0172-2.55*(vq(R)+.012)-1.9*(vq(S)+.0071)<<endl;
 cout<<"max bits flat "<<bits(largestFlat)<<" slope "<<bits(largestRise)<<" coefficient "<<bits(largestC)<<" h "<<bits(largestTall)<<endl;
 cout<<"raw "<<decimal(R)<<" "<<decimal(S)<<" "<<decimal(peak)<<endl;
 return 0;
}
}
int main(int argc,char**argv){
 if(argc>1)tag=argv[1];if(argc>2)gain=atof(argv[2]);if(argc>3)ratio=atof(argv[3]);if(argc>4)taper=atof(argv[4]);if(argc>5)rise=atof(argv[5]);if(argc>6)shift=atof(argv[6]);if(argc>7)toplim=atoi(argv[7]);if(argc>8)edge=atof(argv[8]);if(argc>9)thin=atoi(argv[9]);if(argc>10)mode=atoi(argv[10]);if(argc>11)silent=atoi(argv[11]);if(argc>12)post=atof(argv[12]);
 std::ifstream param(argc>13?argv[13]:"g_k.txt");for(double&t:tweak)assert(param>>t);
 return search();
}
