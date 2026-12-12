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
    if (z.h.lo > T) {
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

// Try to take a prefix of pending in r rows and c columns. A grid is
// right-aligned by row and bottom-aligned by column. If final is true,
// this function must consume at least one label.
void grid(Id n,bool final) {
    Id count=pending.size();
    assert(count>0 && count<=n);
    Id first=pending.front();
    Side x=P.h, y=P.w;
    bool flush=5*n>=6*first || final;
    if(first==hint_for && count<next_hint && !flush) return;

    // Integer heuristics for row count and when to test again.
    Id r=1;
    while((2*r+1)*(2*r+1)*(2*r+1)*(2*r+1)<=16*first) ++r;
    r=max(Id(1),min(r,Id(Q/10/x.hi)));
    Side g=point(slack(first));
    assert(g.hi<x.lo);
    Side available=x-g;
    U f=available.lo>>32;
    hint_for=first;
    next_hint=Id((f*first*r+Z-1)/Z);
    if(count<next_hint && !flush) return;
    if(flush) r=max(Id(1),min(r,Id(count*Z/(f*n+Z))));

    auto id=[&](Id i,Id j) {
        assert(i+j*r<count);
        return pending[i+j*r];
    };
    Id c=0;
    Side W{};
    while(c*r<count) {
        Side newW=W+reciprocal(id(0,c));
        if(newW.hi>available.lo) break;
        W=newW;
        ++c;
    }
    if(!flush && c*r>=count && W.hi+reciprocal(n).hi<=available.lo) {
        U left=(available.lo-W.hi)>>32;
        next_hint=max((Id((left*n+Z-1)/Z)+c)*r,(c+1)*r);
        return;
    }
    c=min(c,count/r);
    assert(c>0 && c*r<=count);
    Side H=g;
    for(Id i=0;i<r;i++) H=H+reciprocal(id(i,0)+1);
    assert(H.hi<y.lo);

    Y.assign(c,Side{}); X.resize(c+1); previous.resize(c+1);
    for(Id i=0;i<r;i++) {
        X[c]=x;
        for(Id j=c;j>0;j--) X[j-1]=X[j]-reciprocal(id(i,j-1));
        // The horizontal shift of a step times its height difference.
        if(i) for(Id j=1;j<c;j++)
            record(X[j]-previous[j],Y[j-1]-Y[j]);
        // The left strip in this row. The last one includes the corner.
        record(X[0],i+1==r ? H-Y[0] : reciprocal(id(i,0)+1));
        for(Id j=0;j<c;j++) {
            Y[j]=Y[j]+reciprocal(id(i,j)+1);
            // The top strip above this column.
            if(i+1==r) record(reciprocal(id(i,j)),H-Y[j]);
        }
        previous.swap(X);
    }
    static std::ofstream hints("grid.txt");
    assert(hints);
    hints << n << " " << r << " " << c << " " << decimal(g.lo) << "\n";
    pending.erase(pending.begin(),pending.begin()+c*r);
    P=ordered(x,y-H);
    ++grids;
    compare::stage(grids,n,pending.size());
    grid_tiles+=c*r;
}

void run() {
    Id n=seed, held=0, progress=10000000;
    Side w=reciprocal(n),h=reciprocal(n+1);
    while(n<M) {
        if(n>=progress) {
            std::cout<<"next "<<n<<" waiting "<<waiting.size()
                     <<" pending "<<pending.size()<<std::endl;
            progress+=M/50;
        }
        U s=slack(n), minimum_end=s*4/5;
        if(!waiting.empty() && waiting[0].h.lo>=h.hi+s &&
           waiting[0].w.lo>=w.hi+minimum_end) {
            std::pop_heap(waiting.begin(),waiting.end());
            auto [H,W]=waiting.back();
            waiting.pop_back();
            ++rows;
            do {
                record(H-h,w);
                W=W-w;
                ++n;
                w=h; h=reciprocal(n+1);
            } while(n<M && W.lo>=w.hi+minimum_end);
            record(H,W);
        } else {
            assert(pending.empty() || pending.back()<n);
            pending.push_back(n);
            ++held;
            ++n;
            w=h; h=reciprocal(n+1);
            grid(n,false);
        }
    }
    while(!pending.empty()) grid(n,true);
    assert(n==M && grid_tiles==held);
    for (Box z:waiting) compare::take(z);
    compare::result(P);
    std::cout << "Candidate grids " << grids << " labels " << grid_tiles
              << " ordinary rows " << rows << "\n";
}
} // namespace
int main() {
    compare::init();
    setup();
    run();
}

