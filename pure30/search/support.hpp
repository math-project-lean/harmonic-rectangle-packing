#include <cmath>
#include <array>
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

