#pragma once
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <numeric>
#include <vector>
namespace route {
using std::vector;
using u64=std::uint64_t;
using u128=unsigned __int128;
// At output j we require the item originally at p[j].
// A path and a collection of even cycles determine the two half-permutations.
inline void build(const vector<int>& p, vector<u64>& z, int base=0, int power=0) {
 const int n=p.size(), stride=1<<power;
 if(n<2)return;
 assert(2*power+1<64);
 vector<int> inv(n,-1);
 for(int j=0;j<n;++j){assert(p[j]>=0 && p[j]<n && inv[p[j]]==-1);inv[p[j]]=j;}
 vector<int> color(n,-1);
 auto go=[&](int j){
     for(;;) {
        if(color[j]!=-1){assert(color[j]==0);return;}
        color[j]=0;
        int r=j^1;
        if(r>=n)return;
        assert(color[r]==-1);color[r]=1;
        int t=p[r]^1;
        if(t>=n)return;
        j=inv[t];
     }
 };
 if(n%2)go(inv[n-1]);
 for(int j=0;j<n;j++)if(color[j]==-1)go(j);
 vector<int> even((n+1)/2,-1),odd(n/2,-1);
 for(int j=0;j<n;++j){
    int c=color[j];
    if(c==0){
       even[j/2]=p[j]/2;
       if(p[j]%2) z[base+(p[j]-1)*stride] |= u64(1)<<(power*2);
       if(j%2) z[base+(j-1)*stride] |= u64(2)<<(power*2);
    }else odd[j/2]=p[j]/2;
 }
 build(even,z,base,power+1);
 build(odd,z,base+stride,power+1);
}
template<typename T> void replay(const vector<u64>& z,vector<T>& v){
 int n=v.size();assert(z.size()==v.size());
 for(int s=0;(1<<s)<n;++s)for(int i=0;i<n;++i)if(z[i]>>(2*s)&1){
   assert(i+(1<<s)<n);std::swap(v[i],v[i+(1<<s)]);
 }
 for(int s=30;s>=0;--s)if((1<<s)<n)for(int i=0;i<n;++i)if(z[i]>>(2*s+1)&1){
   assert(i+(1<<s)<n);std::swap(v[i],v[i+(1<<s)]);
 }
}
inline vector<u64> switches(const vector<int>& p){
 vector<u64> z(p.size());build(p,z);
 vector<int> q(p.size());std::iota(q.begin(),q.end(),0);replay(z,q);assert(p==q);
 return z;
}
}
