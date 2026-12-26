// This program constructs untrusted candidate inputs. No build or Lean
// checker links to this code. All files contain explicit integer tables.
#include <filesystem>
#include <map>
#include <stdexcept>
#include "support.hpp"
using namespace std;
using A=vector<U>;
struct Record { U x,y; };
constexpr Id Max=65536;
Id batchsize=8192;
string folder="proof";
U mask(int b){return (U(1)<<b)-1;}
U get(U x,int pos,int b){return (x>>pos)&mask(b);}
Side un(U x){return {x%Q,x%Q+(x>>80)};}
U field(Side x){assert(x.lo<Q&&x.hi>=x.lo&&x.hi-x.lo<(U(1)<<48));return x.lo+(x.hi-x.lo)*Q;}
Record fields(Box x){return {field(x.h),field(x.w)};}
template<class T> T read1(istream &i){T t;i.read((char*)&t,sizeof t);assert(i);return t;}
template<class T> void put1(ostream&o,T v){o.write((const char*)&v,sizeof v);assert(o);}
template<class T> void writevec(ostream&o,const vector<T>&a){if(!a.empty())o.write((const char*)a.data(),sizeof(T)*a.size());assert(o);}
A readvec(istream &i,Id n){A a(n);i.read((char*)a.data(),16*n);assert(i);return a;}
template<class T> void more(vector<T>&a,const vector<T>&b){a.insert(a.end(),b.begin(),b.end());}
void more(vector<Record>&a,const A&x,const A&y){assert(x.size()==y.size());for(int i=0;i<x.size();++i)a.push_back({x[i],y[i]});}
struct Stream{
 vector<Record> src,dst;
 A beg,stop,pl,mi;
 U R=0,S=0;
 Id size(int i)const{
   switch(i){
     case 0:return src.size();case 1:return dst.size();case 2:return beg.size();
     case 3:return stop.size();case 4:return pl.size();default:return mi.size();
   }
 }
};
struct Item:Stream{
 string kind,info;
 vector<A> dat;
 Item(string k):kind(k){}
 void args(initializer_list<U> a){for(auto t:a)info+=" "+decimal(t);}
};
struct Writer{
 int next=0,leaf=0,total=0;
 U R=0,S=0;
 ofstream index,jobs,wires[6];
 Stream cur;
 vector<A> vals;
 Writer(){
   filesystem::create_directories(folder+"/raw");
   filesystem::create_directories(folder+"/channels");
   index.open(folder+"/blocks.txt");jobs.open(folder+"/jobs.txt");
   for(int k=0;k<6;k++)wires[k].open(folder+"/channels/s"+to_string(k),ios::binary);
 }
 void finish(){
   if(!leaf)return;
   ofstream o(folder+"/raw/L"+to_string(next),ios::binary);
   put1(o,Id(vals.size()));
   for(auto&a:vals){put1(o,Id(a.size()*2));writevec(o,a);}
   index<<next<<" "<<leaf<<" "<<decimal(cur.R)<<" "<<decimal(cur.S);
   for(int k=0;k<6;++k)index<<" "<<cur.size(k);
   index<<"\n";
   writevec(wires[0],cur.src);writevec(wires[1],cur.dst);
   writevec(wires[2],cur.beg);writevec(wires[3],cur.stop);
   writevec(wires[4],cur.pl);writevec(wires[5],cur.mi);
   R+=cur.R;S+=cur.S;
   cur=Stream{};vals.clear();leaf=0;++next;
 }
 void add(Item &x){
   for(int i=0;i<6;i++){
     assert(x.size(i)<=Max);
     if(x.size(i)+cur.size(i)>Max){finish();break;}
   }
   jobs<<next<<" "<<leaf<<" "<<vals.size()<<" "<<x.kind<<" "<<decimal(x.R)<<" "<<decimal(x.S)<<x.info<<"\n";
   more(cur.src,x.src);more(cur.dst,x.dst);more(cur.beg,x.beg);more(cur.stop,x.stop);more(cur.pl,x.pl);more(cur.mi,x.mi);
   cur.R+=x.R;cur.S+=x.S;
   ++leaf;++total;
   for(auto&a:x.dat)vals.push_back(std::move(a));
 }
 void done(){
   finish();
   cout<<"leaf count "<<total<<" blocks "<<next<<" R "<<decimal(R)<<" S "<<decimal(S)<<endl;
   assert(R==U(1150102626981413510ULL)*10000+3393 && S==U(463000104985444962ULL)*10000+516);
   index.close();jobs.close();
   for(auto &s:wires)s.close();
 }
};
template<class T> vector<T> batch(istream& f,int len){
 vector<T> a(len);
 f.read((char*)a.data(),sizeof(T)*len);
 assert(f.gcount()%sizeof(T)==0);
 a.resize(f.gcount()/sizeof(T));return a;
}
template<int N> void load(Item &x,vector<array<U,N>> &a){
 x.dat.resize(N);
 for(auto&e:a)for(int j=0;j<N;++j)x.dat[j].push_back(e[j]);
}
void ordinary(Writer &out){
 for(int f=0;f<4;f++) {
   ifstream o("m_line"+to_string(f/2)+to_string(f%2),ios::binary);assert(o);
   while(o.peek()!=EOF){
     auto a=batch<array<U,10>>(o,batchsize);
     Item x("Line");
     x.args({a.size(),U(f/2),U(f%2)});
     for(auto &v:a){
        x.src.push_back({v[0],v[1]});x.dst.push_back({v[8],v[9]});
        U b=get(v[2],0,33),m=get(v[2],33,20),hi=get(v[5],48,48),e=v[4]>>59;
        x.beg.push_back(b);x.stop.push_back(b+m);x.pl.push_back(v[6]);x.mi.push_back(v[7]);
        x.R+=m*hi+e;x.S+=m*hi;
     }
     load<10>(x,a);out.add(x);
   }
 }
 out.finish();
 for(int f=0;f<2;f++){
   ifstream o("m_cut"+to_string(f),ios::binary);assert(o);
   while(o.peek()!=EOF){
     auto a=batch<array<U,9>>(o,16384);
     Item x("Cut");x.args({a.size(),U(f)});
     for(auto &v:a){
        x.src.push_back({v[0],v[1]});x.dst.push_back({v[5],v[6]});
        x.beg.push_back(v[2]);x.stop.push_back(v[2]+1);
     }
     for(auto &v:a)x.dst.push_back({v[7],v[8]});
     load<9>(x,a);out.add(x);
   }
 }
 out.finish();
 ifstream o("m_waste",ios::binary);assert(o);
 while(o.peek()!=EOF){
   auto a=batch<array<U,3>>(o,32768);
   Item x("Waste");x.args({a.size()});
   for(auto &v:a){
      x.src.push_back({v[0],v[1]});
      x.R+=un(v[1]).hi*v[2];x.S+=un(v[0]).hi;
   }
   load<3>(x,a);out.add(x);
 }
 out.finish();
}
void panels(Writer &out){
 ifstream o("panels.gen",ios::binary);assert(o);
 while(o.peek()!=EOF){
   Item x("Panels");
   Id r=read1<Id>(o),k=read1<Id>(o),n=read1<Id>(o);
   x.args({n,r,k});x.R=read1<U>(o);x.S=read1<U>(o);
   auto &a=x.dat;
   for(int j=0;j<16;++j)a.push_back(readvec(o,j<6?n:j<12?n*r:n*max(k,Id(1))));
   more(x.src,a[3],a[2]);
   more(x.beg,a[0]);
   for(int i=0;i<n;++i)x.stop.push_back(a[0][i]+a[1][i]*r);
   more(x.pl,a[8]);more(x.pl,a[14]);more(x.mi,a[9]);more(x.mi,a[15]);
   out.add(x);
 }
 out.finish();
}
void early(Writer &out){
 ifstream o("grids.gen",ios::binary);assert(o);
 vector<Item> splits;
 Record last;
 while(o.peek()!=EOF){
   auto [r,c,X,Y,H,z,w]=read1<array<U,7>>(o);
   Id n=r*c;
   Item x("Mosaic");
   x.args({r,c,X,H});
   for(int j=0;j<7;++j)x.dat.push_back(readvec(o,n+(j>=5)));
   x.src.push_back({un(H).hi,X});
   more(x.dst,x.dat[5],x.dat[6]);
   more(x.beg,x.dat[0]);for(auto b:x.beg)x.stop.push_back(b+1);
   out.add(x);
   Item y("Double");y.src.push_back({X,Y});y.dst.push_back({un(H).hi,X});
   y.dst.push_back({z,w});y.args({X,Y,H,z,w});splits.push_back(y);
   last={z,w};
 }
 out.finish();
 for(auto&v:splits)out.add(v);
 ifstream p("m_panel",ios::binary);assert(p);
 bool first=true;
 Record exit{};
 while(p.peek()!=EOF){
   auto a=batch<array<U,7>>(p,16384);
   Item x("Slice");x.args({a.size()});
   x.dat.resize(8);
   for(auto &d:a){
      auto [b,r,c,w,h,v,z]=d;
      if(first){
         first=false;
         Item y("Split");y.args({last.x,last.y,v,42});y.src.push_back(last);
         y.dst.resize(42,{last.y,v});out.add(y);
      }
      Record m=fields(ordered(point(h),un(v)-point(w)));
      U rem=field(un(z)-point(h));
      exit={rem,v};
      U rec[]={z,v,w,h,m.x,m.y,rem,v};
      for(int j=0;j<8;++j)x.dat[j].push_back(rec[j]);
   }
   auto &v=x.dat;
   more(x.src,v[0],v[1]);
   more(x.dst,v[3],v[2]);more(x.dst,v[4],v[5]);more(x.dst,v[6],v[7]);
   out.add(x);
 }
 ifstream s("m_stops",ios::binary);assert(s);
 while(s.peek()!=EOF){
    auto [v,h]=read1<Record>(s);
    Record t=fields(ordered(un(v),un(h)));
    Item x("Turn");x.args({h,v,t.x,t.y});x.src.push_back({h,v});x.dst.push_back(t);
    out.add(x);
 }
 out.finish();
 assert(exit.x==field({8934201666853969494ULL,8934201666853970657ULL}));
 assert(exit.y==field({8767051039057630762ULL,8767051039057630791ULL}));
}
void anchors(){
   Record exit={field({8934201666853969494ULL,8934201666853970657ULL}),field({8767051039057630762ULL,8767051039057630791ULL})};
   ofstream o0(folder+"/channels/s0",ios::binary|ios::app),o1(folder+"/channels/s1",ios::binary|ios::app);
   put1(o0,exit);
   ifstream init("seed.txt");Id a,n;init>>a>>n;assert(a==2000&&n==1888);
   vector<Record> seed;
   A h,w;
   for(Id i=0;i<n;++i){
     Side H=input_side(init),W=input_side(init);
     h.push_back(field(H));w.push_back(field(W));put1(o1,Record{field(H),field(W)});
   }
   ofstream raw(folder+"/raw/inlet",ios::binary);
   put1(raw,Id(2));put1(raw,Id(2*n));writevec(raw,h);put1(raw,Id(2*n));writevec(raw,w);
   ofstream o2(folder+"/channels/s2",ios::binary|ios::app),o3(folder+"/channels/s3",ios::binary|ios::app);
   put1(o2,U(M));put1(o3,U(2000));
}
}
int main(int argc,char**argv){
 if(argc>1)folder=argv[1];if(argc>2)batchsize=stoi(argv[2]);
 Writer out;ordinary(out);cout<<"ordinary "<<out.next<<endl;panels(out);cout<<"panels "<<out.next<<endl;early(out);out.done();anchors();
}

