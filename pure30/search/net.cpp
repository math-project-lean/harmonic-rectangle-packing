// Make local witnesses for four shared incidence matrices.
#include <filesystem>
#include <chrono>
#include <map>
#include <cstring>
#include "wire.hpp"
#include "support.hpp"
using namespace std;
using Vec=vector<int>;
template<class T> void put(ostream&o,T x){o.write((const char*)&x,sizeof x);}
template<class T> void store(ostream&o,const vector<T>&v){
 if(!v.empty())o.write((const char*)v.data(),sizeof(T)*v.size());assert(o);
}
template<class T> vector<T> fetch(string name){
 ifstream f(name,ios::binary|ios::ate);assert(f);Id b=f.tellg();assert(b%sizeof(T)==0);
 vector<T> v(b/sizeof(T));f.seekg(0);f.read((char*)v.data(),b);assert(f);
 return v;
}
struct Pairs{U x,y;auto operator<=>(const Pairs&)const=default;};
struct Codes{
 string lane;
 vector<int> group,beg{0},end;
 vector<uint16_t> owner;
 void add(int id,int n){
   if(n){
      assert(n<=65536 && group.size()<65535);
      owner.resize(beg.back()+n,group.size());group.push_back(id);
      beg.push_back(beg.back()+n);
   }
 }
 int size(){return group.size();}
 int len(int i){return beg[i+1]-beg[i];}
 int pos(int i){return beg[i];}
 string name(int i){return lane+"_"+to_string(group[i]);}
};
string root="proof",raw,chan;
ofstream logg;
void saveCodes(string name,const Vec&p){
   bool id=true;for(int i=0;i<p.size();++i)if(p[i]!=i){id=false;break;}
   int k=id?0:bit_width(unsigned(p.size()-1));
   assert(k<=16);
   logg<<name<<" "<<p.size()<<" "<<k<<"\n";
   if(k){
      auto v=route::switches(p);
      int m=(p.size()+3)/4;
      vector<U> out(m);
      for(int i=0;i<v.size();++i){
          assert(v[i]<(Id(1)<<32));
          out[i%m]|=U(v[i])<<(32*(i/m));
      }
      ofstream o(raw+"C"+name,ios::binary);store(o,out);
   }
}
void loadCodes(Codes&l,Codes&r,int lane){
    l.lane=to_string(lane);r.lane=lane<4?to_string(lane+1):"G"+to_string(lane);
    ifstream f(root+"/blocks.txt");assert(f);
    int k,m,b[6];string u,v;
    while(f>>k>>m>>u>>v){
       for(auto&n:b)f>>n;
       l.add(k,b[lane]);if(lane<4)r.add(k,b[lane+1]);
    }
    if(lane==0){l.add(-1,1);r.add(-1,1888);}
    if(lane==2){l.add(-1,1);r.add(-1,1);}
    if(lane>=4){
       ifstream g(root+"/roll.txt");assert(g);
       int count,j,a,n;g>>count>>u;
       while(g>>j>>a>>n)l.add(-j-1,n);
    }
}
template<class T> struct Slot{
 T item;int i;
 bool operator<(const Slot &b)const{
   if(item!=b.item)return item<b.item;return i<b.i;
 }
};
template<class T> Vec match(const vector<T>&a,const vector<T>&b){
    assert(a.size()==b.size());int n=a.size();
    vector<Slot<T>> x(n),y(n);
    for(int i=0;i<n;++i){x[i]={a[i],i};y[i]={b[i],i};}
    sort(x.begin(),x.end());sort(y.begin(),y.end());
    Vec ret(n);int bad=0;
    for(int j=0;j<n;++j){
       if(x[j].item!=y[j].item){
           if(++bad<8){
             cerr<<"Mismatch "<<j<<" @ "<<x[j].i<<" / "<<y[j].i<<" ";
             if constexpr(is_same_v<T,Pairs>){
                auto show=[](Pairs v){cerr<<decimal(v.x%Q)<<"/"<<decimal(v.x>>80)<<" "<<decimal(v.y%Q)<<"/"<<decimal(v.y>>80)<<" ";};
                show(x[j].item);show(y[j].item);
             }else cerr<<decimal(x[j].item)<<" "<<decimal(y[j].item);
             cerr<<endl;
           }
       }
       ret[x[j].i]=y[j].i;
    }
    if(bad){cerr<<"Mismatch count "<<bad<<endl;abort();}
    return ret;
}
void fees(vector<U>&a,Codes&dst,Vec&to,int lane){
    auto b=fetch<U>(chan+"w"+to_string(lane));
    a.insert(a.end(),b.begin(),b.end());int N=a.size();to.resize(N);
    auto key=[](U x)->int{return x&((1<<19)-1);};
    Vec p(410001);
    for(auto v:a){assert(key(v)<410000);p[key(v)+1]++;}
    partial_sum(p.begin(),p.end(),p.begin());
    Vec rank=p;
    vector<U> sorted(N);
    for(int j=0;j<N;++j){
       int i=rank[key(a[j])]++;
       to[j]=i;sorted[i]=a[j];
    }
    auto record=[&](int u,int v){
       ofstream out(raw+dst.lane+"_"+to_string(dst.size()),ios::binary);
       out.write((const char*)(sorted.data()+u),(v-u)*16);assert(out);
       dst.add(dst.size(),v-u);
    };
    int first=0;
    for(int j=45000;j<405448;++j){
       U width=0,c=0,k=0;
       for(int i=p[j];i<p[j+1];++i){
           auto x=sorted[i];assert(key(x)==j && (x>>127)==(i+1==p[j+1]));
           auto sign=x>>127?-1:1;
           width+=sign*((x>>19)&((1<<28)-1));
           k+=sign*((x>>47)&((U(1)<<41)-1));
           c+=sign*((x>>88)&((U(1)<<39)-1));
       }
       assert(width==0&&c==0&&k==0);
       if(p[j+1]-first>65536){record(first,p[j]);first=p[j];}
    }
    record(first,N);
}
template<class T> void run(int lane){
   auto start=chrono::steady_clock::now();
   auto tm=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
   Codes src,dst;
   loadCodes(src,dst,lane);
   logg.open(root+"/net"+to_string(lane)+".txt");
   vector<T>a=fetch<T>(chan+"s"+to_string(lane));
   Vec to;
   if(lane<4)to=match(a,fetch<T>(chan+"s"+to_string(lane+1)));
   else if constexpr(is_same_v<T,U>)fees(a,dst,to,lane);
   cout<<"network "<<lane<<" items "<<a.size()<<" matching "<<tm()<<"s"<<endl;
   assert(a.size()==src.beg.back()&&a.size()==dst.beg.back());
   int h=src.size(),w=dst.size();
   logg<<"size "<<h<<" "<<w<<"\n";
   vector<Vec> dest(w);
   int chunks=0;
   for(int i=0;i<h;++i){
      int base=src.pos(i),size=src.len(i);
      vector<Vec> sub(w);
      for(int j=0;j<size;++j)sub[dst.owner[to[base+j]]].push_back(j);
      Vec perm;perm.reserve(size);
      int parts=0;
      for(auto&q:sub)parts+=!q.empty();
      ofstream row(raw+"B"+to_string(lane)+"_"+to_string(i),ios::binary);
      put(row,Id(parts));
      chunks+=parts;
      for(int j=0;j<w;++j){
         auto& bucket=sub[j];if(bucket.empty())continue;
         put(row,Id(j));put(row,Id(bucket.size()));
         vector<U> x,y;x.reserve(bucket.size());y.reserve(bucket.size());
         for(int e:bucket){
            auto z=a[base+e];
            perm.push_back(e);
            dest[j].push_back(to[base+e]-dst.pos(j));
            if constexpr(is_same_v<T,Pairs>){x.push_back(z.x);y.push_back(z.y);}
            else x.push_back(z);
         }
         store(row,x);store(row,y);
      }
      assert(perm.size()==size);
      saveCodes(src.name(i),perm);
   }
   for(int j=0;j<w;++j){
      assert(dest[j].size()==dst.len(j));
      if(lane<4)saveCodes(dst.name(j),dest[j]);
      else{
         Vec inv(dst.len(j),-1);
         for(int k=0;k<inv.size();++k)inv[dest[j][k]]=k;
         saveCodes(dst.name(j),inv);
      }
   }
   logg.close();
   cout<<"network "<<lane<<" "<<h<<" x "<<w<<", nonempty "<<chunks<<", total "<<tm()<<"s"<<endl;
}
}
int main(int argc,char **argv){
 int lane=atoi(argv[1]);if(argc>2)root=argv[2];
 raw=root+"/raw/";chan=root+"/channels/";
 if(lane==0)run<Pairs>(lane);else run<U>(lane);
}

