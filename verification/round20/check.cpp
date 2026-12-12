// The finite construction for the Meir--Moser rectangles.
// Build with a C++20 compiler supporting unsigned __int128. Run make_seed.py
// first. All geometric decisions and output bounds use integer arithmetic.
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
constexpr U Q = U(1) << 112;
constexpr Id M = Id(1) << 33;
constexpr U T = Q / M;           // lengths in units of 1/Q
constexpr int J = 45000, END = 11*J;
constexpr Id seed = 2000;
constexpr U cut_height = T*604/(10*J);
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
    assert(a.lo >= b.hi);
    return {a.lo-b.hi, a.hi-b.lo};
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
    return enclosed(u);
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
    assert(a.lo>0 && b.lo>0 && a.lo<=a.hi && b.lo<=b.hi);
    return {{min(a.lo,b.lo),min(a.hi,b.hi)},
            {max(a.lo,b.lo),max(a.hi,b.hi)}};
}

// Additional check of total empty area, with directed rounding to 2^(-158).
// The smaller side gets 90 bits, the larger 68. The proof of disjointness
// uses the partitions, not this redundant area test.
struct Area {
    U lo=0,hi=0;
    void include(Box z) {
        U h=z.h.hi, w=z.w.hi;
        lo=add(lo,mul(z.h.lo>>22,z.w.lo>>44));
        hi=add(hi,mul(((h-1)>>22)+1,((w-1)>>44)+1));
    }
} area;

struct Bucket {
    Id number=0;
    U width=0,height=0,long_sum=0,short_sum=0;
};
std::vector<Bucket> buckets(END);
std::vector<U> level(END+21);
std::vector<Box> waiting;
U extraW=0, extraH=0;
Id classified=0, generated=0;

// Terminal boxes contributing directly to the end-piece budget.
// Split the short side into equal parts of length at most T.
void extra(Box z) {
    U p=1+(z.h.hi-1)/T;
    extraW=add(extraW,mul(p,z.w.hi));
    extraH=add(extraH,z.h.hi);
}

int bucket(U h) {
    // A hint only. record() checks every classification against both endpoints.
    static int j=J;
    if(h<=level[j] && h>level[j+1]) return j;
    if(j>J && h<=level[j-1] && h>level[j]) return --j;
    if(j+1<END && h<=level[j+1] && h>level[j+2]) return ++j;
    int a=J,b=END;
    while(b-a>1) {
        int mid=(a+b)/2;
        if(h<=level[mid]) a=mid;
        else b=mid;
    }
    return j=a;
}

// Once assigned to a bucket or to extra, this rectangle is never reused
// before the start of the infinite part.
void record(Side a, Side b) {
    ++generated;
    Box z=ordered(a,b);
    auto [h,w]=z;
    if(h.lo>T) {
        waiting.push_back(z);
        std::push_heap(waiting.begin(),waiting.end());
        return;
    }
    ++classified;
    area.include(z);
    if(h.lo<=cut_height || h.hi>T) { extra(z); return; }
    int j=bucket(h.hi);
    assert(J<=j && j<END && h.hi<=level[j] && h.hi>level[j+1]);
    if(h.lo<=level[j+1]) { extra(z); return; }
    Bucket& bkt=buckets[j];
    ++bkt.number;
    bkt.width=add(bkt.width,w.hi);
    bkt.height=add(bkt.height,h.hi);
    U count_lower=max(U(1),w.lo/h.hi);
    U covered=mul(count_lower,level[j+20]);
    assert(covered<=w.hi);
    U e=w.hi-covered;
    bkt.long_sum=add(bkt.long_sum,max(h.hi,e));
    bkt.short_sum=add(bkt.short_sum,min(h.hi,e));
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
    return (Q/i>>36)*v;
}

Box P;
Id initial=0;
void setup() {
    U B=mul(T,Id(J)*J*J);
    for(int j=J;j<=END+20;++j) level[j]=B/(Id(j)*j*j);
    assert(level[J]==T && level[END]<cut_height);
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
        record(X[0],reciprocal(id(i,0)+1)+(i+1==r?g:Side{}));
        for(Id j=0;j<c;j++) {
            Y[j]=Y[j]+reciprocal(id(i,j)+1);
            // The top strip above this column.
            if(i+1==r) record(reciprocal(id(i,j)),H-Y[j]);
        }
        previous.swap(X);
    }
    pending.erase(pending.begin(),pending.begin()+c*r);
    P=ordered(x,y-H);
    ++grids;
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
    assert(generated==initial-1+(M-seed)+rows+grids);
    assert(generated==classified+waiting.size()+rows);
    for(auto z:waiting) {
        area.include(z);
        extra(z);
    }
    area.include(P);
    constexpr U target=U(1)<<(158-33);
    assert(area.lo<=target && target<=area.hi);
    assert(area.hi-area.lo<target/1000000000);
}

void report() {
    std::ofstream out("bins.tsv",std::ios::binary);
    assert(out);
    out<<J<<" "<<M<<" 112 "<<decimal(extraW)<<" "<<decimal(extraH)
       <<" "<<decimal(P.h.lo)<<" "<<decimal(P.h.hi)
       <<" "<<decimal(P.w.lo)<<" "<<decimal(P.w.hi)<<"\n";
    for(int j=J;j<END;j++) {
        auto v=buckets[j];
        if(!v.number) continue;
        out<<j<<" "<<v.number<<" "<<decimal(v.width)<<" "<<decimal(v.height)
           <<" "<<decimal(v.long_sum)<<" "<<decimal(v.short_sum)<<"\n";
    }
    out.close();
    assert(out);
    std::cout<<"placed "<<M-1<<"\n"
             <<"grid_tiles "<<grid_tiles<<" grids "<<grids<<" rows "<<rows<<"\n"
             <<"free_boxes_including_P "<<classified+waiting.size()+1<<"\n"
             <<"free_area_units_2^-158 "<<decimal(area.lo)<<" "<<decimal(area.hi)<<"\n"
             <<"expected_area_units_2^-158 "<<decimal(U(1)<<125)<<"\n"
             <<"geometry replay complete; run certificate.py for the interface bounds.\n";
}
} // namespace

int main() {
    setup();
    run();
    report();
}
