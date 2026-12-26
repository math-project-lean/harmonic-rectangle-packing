// Optional producer of candidate grid dimensions for the Lean proof.
// The optional numerical comparison files are not inputs to the proof.
#ifdef NDEBUG
#error Assertions are part of the verification. Do not disable them.
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
using std::max;
using std::min;
using U = unsigned __int128;
using Id = std::uint64_t;
constexpr U Q = U(1) << 80;
constexpr Id M = Id(1) << 33;
constexpr U T = Q / M;           // lengths in units of 1/Q
constexpr int J = 45000, END = 11*J;
constexpr Id seed = 2000;
constexpr U Z = Q >> 32;
constexpr U umax = ~U(0);

U add(U a, U b) {
    assert(a <= umax-b);
    return a+b;
}
U mul(U a, U b) {
    U c;
    bool overflow = __builtin_mul_overflow(a,b,&c);
    assert(!overflow);
    return c;
}
std::string decimal(U x) {
    std::string s;
    do { s.push_back(char('0'+x%10)); x/=10; } while (x);
    std::reverse(s.begin(),s.end());
    return s;
}

struct Side { U lo, hi; };
Side point(U p) { return {p,p}; }
Side enclosed(U p) { assert(p < Q); return {p,p+1}; }
Side reciprocal(Id n) { assert(n>=seed && n<=M+1); return enclosed(Q/n); }
Side operator+(Side a, Side b) { return {a.lo+b.lo, add(a.hi,b.hi)}; }
Side operator-(Side a, Side b) {
    assert(a.hi >= b.lo);
    return {a.lo >= b.hi ? a.lo-b.hi : 0, a.hi-b.lo};
}
Side input_side(std::ifstream& file) {
    std::string s;
    file >> s;
    assert(file && !s.empty());
    U u=0;
    for(char c:s) {
        assert(c>='0' && c<='9');
        u=add(mul(u,10),c-'0');
    }
    assert(u>0);
    return enclosed(u >> 32);
}

struct Box {
    Side h,w;
    bool operator<(const Box& b) const {
        if(h.lo!=b.h.lo) return h.lo<b.h.lo;
        if(h.hi!=b.h.hi) return h.hi<b.h.hi;
        if(w.lo!=b.w.lo) return w.lo<b.w.lo;
        return w.hi<b.w.hi;
    }
};
Box ordered(Side a, Side b) {
    assert(a.lo<=a.hi && b.lo<=b.hi);
    return {{min(a.lo,b.lo),min(a.hi,b.hi)},
            {max(a.lo,b.lo),max(a.hi,b.hi)}};
}

// Cross-check only. None of the following totals is an input to Lean.
// A rolling sum here is independent of the 16-term sums in HR.Tally.
namespace compare {
constexpr int firstBin=45000, lastBin=495000;
constexpr U threshold=T*604/(10*firstBin);
constexpr U numerator=T*U(firstBin)*firstBin*firstBin;
std::vector<U> levels(lastBin+21);
std::vector<U> sums(lastBin);
U R=0, S=0;
Id ordinary=0, auxiliary=0, diverted=0;
void init() {
    for (Id j=firstBin; j<levels.size(); ++j)
        levels[j]=numerator/(j*j*j);
    assert(levels[firstBin]==T && levels[lastBin]<threshold);
}
int bin(U hi) {
    static int k = firstBin;
    if (!(hi<=levels[k] && hi>levels[k+1])) {
        int a=firstBin,b=lastBin;
        while (b-a>1) {
            int m=(a+b)/2;
            if (levels[m]>=hi) a=m; else b=m;
        }
        k=a;
    }
    return k;
}
U up(U x) { return add(x,65535)>>16; }
void take(Box z) {
    auto [h,w]=z;
    if (h.lo>threshold && h.hi<=T) {
        int j=bin(h.hi);
        assert(h.hi<=levels[j] && h.hi>levels[j+1]);
        if (h.lo>levels[j+1]) {
            if (j==155521) ++diverted;
            else {
                const U m=max(U(1),w.lo/h.hi);
                const U credit=mul(m,levels[j+20]);
                const U end=w.hi>credit ? w.hi-credit : 0;
                sums[j]=add(sums[j],up(w.hi));
                R=add(R,up(max(h.hi,end)));
                S=add(S,up(min(h.hi,end)));
                ++ordinary;
                return;
            }
        }
    }
    ++auxiliary;
    const U p=add(h.hi,T-1)/T;
    R=add(R,up(mul(p,w.hi)));
    S=add(S,up(h.hi));
}
void stage(Id g,Id i,Id n) {
    static std::ofstream f("stages.tsv");
    f<<g<<" "<<i<<" "<<n<<" "<<decimal(R)<<std::endl;
    assert(f);
}
void result(Box p) {
    U rolling=0,best=0;
    int left=0;
    for (int j=firstBin;j<lastBin;++j) {
        rolling=add(rolling,mul(sums[j],j));
        if (j>=firstBin+16) {
            U gone=mul(sums[j-16],j-16);
            assert(rolling>=gone);
            rolling-=gone;
        }
        if (rolling>best) { best=rolling; left=j-15; }
    }
    std::ofstream f("totals.txt");
    assert(f);
    f<<"peak "<<decimal(best)<<"\nleft "<<left
      <<"\nlong "<<decimal(R)<<"\nshort "<<decimal(S)
      <<"\nordinary "<<ordinary<<"\nauxiliary "<<auxiliary<<"\ndiverted "<<diverted
      <<"\nshort_lo "<<decimal(p.h.lo)<<"\nshort_hi "<<decimal(p.h.hi)
      <<"\nlong_lo "<<decimal(p.w.lo)<<"\nlong_hi "<<decimal(p.w.hi)<<"\n";
    assert(f);
}
} // namespace compare

// Only the nonterminal boxes can affect a later decision.
std::vector<Box> waiting;
void record(Side a, Side b) {
    Box z=ordered(a,b);
    if (true) {
        waiting.push_back(z);
        std::push_heap(waiting.begin(),waiting.end());
    } else compare::take(z);
}

// Coefficients only choose exact rational cuts. No approximation theorem
// about the power law used to produce the table is needed.
Id coefficients[1600];
U slack(Id i) {
    assert(i>=seed && i<M);
    int e=63-std::countl_zero(i);
    Id length=Id(1)<<(e-6), rem=i&(length-1);
    Id j=(e-10)*64+((i>>(e-6))-64);
    assert(j+1<1600);
    Id v=(coefficients[j]*(length-rem)+coefficients[j+1]*rem)>>(e-6);
    assert(v>0 && v<(Id(1)<<32));
    return ((Q/i)*v)>>36;
}

Box P;
Id initial=0;
void setup() {
    std::ifstream tab("coeff.txt");
    for(Id& v:coefficients) {
        tab>>v;
        assert(tab && v>0 && v<(Id(1)<<32));
    }
    std::ifstream file("seed.txt");
    Id n;
    file>>n>>initial;
    assert(file && n==seed && initial==1888);
    P={input_side(file),input_side(file)};
    assert(P.h.hi<=P.w.lo);
    for(Id i=1;i<initial;++i) {
        Side a=input_side(file), b=input_side(file);
        record(a,b);
    }
}

// The increasing list of labels held for the next staggered grid.
std::vector<Id> pending;
std::vector<Side> Y, X, previous;
Id grid_tiles=0, grids=0, rows=0;
Id next_hint=0, hint_for=0;

// Diagnostic extension to lean/data/grid_hints.cpp. No part of the certificate reads this.
constexpr U unit=U(1)<<64;
Id pauses=0, singles=0, skipped=0, longest=0;
Id jumpTiles=0,jumps=0,bulkCount=0,bulkGaps=0;
Side run_width(Id n, Id m) {
    U a=U(m)*(m-1)/2;
    U center=mul(Q,m)/n;
    U z=mul(Q,a);
    return Side{center,center+1}-Side{z/(U(n)*(n+m)),z/(U(n)*n)+1};
}

Id try_many(Id n,Id left,Side H,Side W,U d,Side &used) {
    using namespace compare;
    Side w=reciprocal(n),h=reciprocal(n+1);
    if (H.lo<h.hi || W.lo<d+w.hi*2 || left<2) return 0;
    Id m=Id(min(U(left),(W.lo-d)/w.hi));
    U low=H.lo-h.hi;
    if(low<=threshold || low>T) return 0;
    int j=bin(low);
    if(j==155521) return 0;
    for(int k=0;k<16 && m>=2;k++,m/=2) {
        U high=H.hi-Q/(n+m);
        if(high>levels[j] || high>Q/(n+m-1)) continue;
        used=run_width(n,m);
        if(used.hi+d>W.lo) continue;
        U cost=mul(max(U(1),Q/(n+m-1)/high),levels[j+20]);
        U e=w.hi>cost?w.hi-cost:0;
        sums[j]=add(sums[j],mul(m,up(w.hi)));
        R=add(R,mul(m,up(max(high,e))));
        S=add(S,mul(m,up(min(high,e))));
        ordinary+=m;
        jumpTiles+=m;
        ++jumps;
        return m;
    }
    return 0;
}

// Observational only. Never changes a cut or the assignment of a label.
namespace profile {
Id observed=0, tiles=0, fit=0, fitTiles=0, neighbors=0, sameLength=0;
Id blocks=0, grouped=0, groupedTiles=0, largest=0;
Id prevEnd=0, prevLen=0, a=0, b=0, len=0, k=0;
Side height{},width{};

bool oneBin(Id first,Id stop,Id m,Side H,Side W) {
    using namespace compare;
    if (H.lo < reciprocal(first+1).hi || mul(m,reciprocal(first).hi)>W.lo) return false;
    U low=H.lo-reciprocal(first+1).hi;
    if(low<=threshold || low>T) return false;
    U high=H.hi-Q/stop;
    if(high>T || high>Q/(stop-1)) return false;
    int j=bin(low);
    return j!=155521 && levels[j+1]<low && high<=levels[j];
}

void finish() {
    if(k>=2) {
        ++blocks; grouped+=k; groupedTiles+=b-a; largest=max(largest,k);
    }
    k=0;
}

void observe(Id start,Id stop,Side H,Side W) {
    Id m=stop-start;
    ++observed; tiles+=m;
    if(prevEnd==start) { ++neighbors; if(prevLen==m) ++sameLength; }
    prevEnd=stop; prevLen=m;
    if(!oneBin(start,stop,m,H,W)) { finish(); return; }
    ++fit; fitTiles+=m;
    if(k && b==start && len==m) {
        Side u{min(H.lo,height.lo),max(H.hi,height.hi)};
        Side v{min(W.lo,width.lo),max(W.hi,width.hi)};
        if(oneBin(a,stop,m,u,v)) {height=u; width=v; b=stop; ++k; return;}
    }
    finish();
    height=H; width=W; a=start; b=stop; len=m; k=1;
}

void endStage(){ finish(); prevEnd=0; }
void report() {
    std::cout<<"observed "<<observed<<" tiles "<<tiles<<" eligible "<<fit
        <<" eligibleTiles "<<fitTiles<<" neighbors "<<neighbors<<" sameLength "<<sameLength
        <<" blocks "<<blocks<<" grouped "<<grouped<<" groupedTiles "<<groupedTiles
        <<" largest "<<largest<<std::endl;
}
}


std::ofstream preR("pre_rows",std::ios::binary),preG("pre_grids",std::ios::binary);
void rowfile(Id a,Id m,Side H,Side W){
    U row[]={a,m,H.lo,H.hi,W.lo,W.hi};
    preR.write((char*)row,sizeof row);
}
void gridfile(Id r,Id c,Side x,Side y,Side H) {
    U row[]={r,c,x.lo,x.hi,y.lo,y.hi,H.lo,H.hi};
    preG.write((char*)row,sizeof row);
    preG.write((char*)pending.data(),r*c*8);
}
void scan_to(Id &n,Id stop) {
    while(n<stop) {
        Side w=reciprocal(n),h=reciprocal(n+1);
        U e=slack(n), d=e*4/5;
        if(waiting.empty() || waiting[0].h.lo<h.hi+e || waiting[0].w.lo<w.hi+d) {
            // No row is open. The search picks a legal block of labels to hold.
            Id a=n+1,b=stop;
            for(int k=0;k<33 && a<b;++k) {
                Id i=a+(b-a)/2;
                U margin=slack(i);
                if(!waiting.empty() && waiting[0].h.lo>=reciprocal(i+1).hi+margin &&
                   waiting[0].w.lo>=reciprocal(i).hi+margin*4/5) b=i;
                else a=i+1;
            }
            assert(a==b && a>n && a<=stop);
            ++pauses; skipped+=a-n; singles+=(a==n+1); longest=max(longest,a-n);
            while(n<a) pending.push_back(n++);
            continue;
        }
        std::pop_heap(waiting.begin(),waiting.end());
        auto [H,W]=waiting.back();
        waiting.pop_back(); ++rows; Id firstN=n; Side full=W;
        record(H-h,w); W=W-w; ++n;
        while(n<stop) {
            Side used{};
            Id m=0;
            if(m) { W=W-used; n+=m; continue; }
            w=reciprocal(n); h=reciprocal(n+1);
            if(W.lo<w.hi+d || H.lo<h.hi) break;
            record(H-h,w); W=W-w; ++n;
        }
         rowfile(firstN,n-firstN,H,full); record(H,W);
    }
}

bool apply_grid(Id n,Id r,Id c,Id extra) {
    if(pending.size()<r*c) {
        std::cout<<"short of labels: need "<<r*c<<" got "<<pending.size()<<std::endl;
        return false;
    }
    Id a=pending.front();
    U scaleDiff=unit*(n-a),prod=U(a)*n;
    U spread=(scaleDiff+prod-1)/prod;
    bool bulk=false;
    if (bulk) {
        U x=c-1,y=r*(r-1)/2;
        compare::R=add(compare::R,mul(x+y,spread));
        compare::S=add(compare::S,mul(min(x,y),spread));
        ++bulkCount; bulkGaps+=(r-1)*(c-1);
    }
    Side x=P.h, y=P.w, H=point(extra), W{};
    for(Id i=0;i<r;++i) H=H+reciprocal(pending[i]+1);
    for(Id j=0;j<c;++j) W=W+reciprocal(pending[j*r]);
    if(W.hi>x.lo || H.hi>y.lo) {
        std::cout<<"grid dimensions fail "<<decimal(W.hi)<<" "<<decimal(x.lo)<<" "
                 <<decimal(H.hi)<<" "<<decimal(y.lo)<<std::endl;
        return false;
    }
    gridfile(r,c,x,y,H); Y.assign(c,Side{}); X.resize(c+1); previous.resize(c+1);
    for(Id i=0;i<r;++i) {
        X[c]=x;
        for(Id j=c;j>0;j--) {
            Id v=j-1;
            Id label=pending[i+v*r];
            Side w=reciprocal(label);
            X[v]=X[j]-w;
            if(!bulk && i && v) record(X[v]-previous[v],Y[v-1]-Y[v]);
            if(!v) record(X[0],i+1==r ? H-Y[0] : reciprocal(label+1));
            Y[v]=Y[v]+reciprocal(label+1);
            if(i+1==r) record(w,H-Y[v]);
        }
        previous.swap(X);
    }
    pending.erase(pending.begin(),pending.begin()+r*c);
    P=ordered(x,y-H);
    ++grids;
    compare::stage(grids,n,pending.size());
    grid_tiles+=r*c;
    return true;
}


void first_block() {
    std::vector<Box> boxes;
    std::ifstream f("seed.txt");
    Id start,count;
    f>>start>>count;
    input_side(f); input_side(f);
    for(Id i=1;i<count;++i) {
        Side h=input_side(f), w=input_side(f);
        boxes.push_back({h,w});
    }
    waiting.clear();
    Id jobs[][3] = {{0,2140,99},{1,2023,67},{1,2239,1},{2,2454,48},{3,2000,23},{3,2811,1},{4,2270,33},{6,2094,22},{8,2381,27},{8,2865,1},{11,2341,23},{12,2674,29},{13,2409,22},{14,2581,23},{15,2303,17},{18,2240,14},{18,2565,1},{19,2364,15},{22,2116,11},{22,2712,1},{24,2604,17},{25,2127,10},{25,2440,1},{26,2259,11},{30,2328,12},{42,2621,10},{43,2832,11},{65,2743,8},{66,2431,6},{69,2736,7},{71,2090,4},{73,2652,7},{78,2869,7},{95,2503,4},{106,2725,4},{112,2255,2},{112,2566,1},{115,2320,2},{115,2408,1},{123,2755,4},{124,2322,2},{126,2379,2},{126,2769,1},{127,2257,2},{154,2138,1},{154,2659,1},{159,2254,1},{159,2631,1},{161,2325,2},{166,2507,2},{183,2137,1},{187,2859,2},{188,2502,1},{188,2876,1},{195,2816,2},{197,2509,1},{202,2327,1},{207,2867,2},{211,2139,1},{218,2340,1},{222,2324,1},{227,2632,1},{234,2820,1},{243,2843,1}};
    for (auto [i,a,m]:jobs) {
        auto [H,W]=boxes.at(i);
        Side used{};
        assert(H.lo>=reciprocal(a+1).hi);
        for(Id n=a;n<a+m;++n) {
            used=used+reciprocal(n);
            record(H-reciprocal(n+1),reciprocal(n));
        }
        if(false) used=run_width(a,m);
        assert(W.lo>=used.hi);
        rowfile(a,m,H,W); boxes[i]=ordered(H,W-used);
        ++rows;
    }
    for(auto [h,w]: boxes) record(h,w);
    Id hold[][2] = {{2437,3},{2441,13},{2510,55},{2567,14},{2633,19},{2660,14},{2703,9},{2713,12},{2729,7},{2751,4},{2759,10},{2770,41},{2812,4},{2818,2},{2821,11},{2844,15},{2861,4},{2866,1},{2877,7}};
    for(auto [a,m]:hold) for(Id n=a;n<a+m;++n) pending.push_back(n);
    std::cout<<"initial rows "<<rows<<" deferred "<<pending.size()<<std::endl;
}



}
int main(int argc,char**argv){
 compare::init();setup();
 std::ifstream f("grid.txt");Id n=seed,stop,r,c,extra;
 while(grids<atoi(argv[1]) && f>>stop>>r>>c>>extra) {
   if(!grids) {first_block(); n=stop;} else scan_to(n,stop);
   assert(apply_grid(n,r,c,extra));
 }
 std::cout<<"first "<<n<<" pending "<<pending.size()<<" first "<<pending.front()<<" last "<<pending.back()<<std::endl;
 if(!pending.empty())assert(apply_grid(n,1,pending.size(),T/4));
 std::cout<<"grids "<<grids<<" timepoint "<<n<<" rows "<<rows<<" gridTiles "<<grid_tiles<<" waiting "<<waiting.size()<<std::endl;
 assert(pending.empty());
 std::ofstream o("pre_boxes",std::ios::binary);
 auto dump=[&](auto x){ o.write((char*)&x,sizeof x); };
 dump(n);dump(P);for(auto z:waiting)dump(z);
}
