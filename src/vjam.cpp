// vjam: fewest L-trominoes (V-trominoes) that jam an n x m board (OEIS A238381 when n = m). Same method as ijam.cpp.
//   vjam beam n m WIDTH | vjam prove n m T LOG2CAP DIR
// State: column c has bit 2c = "last cell seen in this column is empty", bit 2c+1 = "next cell is already covered";
// bit 2m = "cell up-left of the next cell is empty", bit 2m+1 = "the cell below the next cell is already covered".
// Jammed = every 2x2 block has at most two empty cells.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <filesystem>
#include <fstream>
#include <omp.h>
#include <parallel/algorithm>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
static int n, m;
static const int PC = 3; // price units per piece
struct Cut { int x1 = 1, x2 = 2; }; // a piece crossing a cut with 1 (2) cells on the left: left pays x1 (x2), right the rest

// Moves at cell (r,j) of a board of width w, rows rmax. leftOpen/rightOpen: strip relaxation (pieces may stick out).
template <class F> static inline void mv(u64 s, int r, int j, int w, const Cut *L, const Cut *R, F f) {
  const u64 E = 1ull << (2 * j), P = E << 1, DG = 1ull << (2 * w), CY = DG << 1;
  int e = (s & E) != 0, dg = (s & DG) != 0, cy = (s & CY) != 0, lf = j > 0 && (s & (E >> 2)), p = (s & P) != 0;
  int around = j > 0 ? dg + e + lf : 0;
  if (around == 3) return;
  bool last = j == w - 1, low = r + 1 < n;
  u64 z = s & ~(E | P | DG | CY); if (!last && e) z |= DG; // the cell above becomes the up-left cell
  auto out = [&](u64 y, bool newP, bool newC, int cost, int kind) {
    if (newC && last) return;
    f(y | (newP ? P : 0) | (newC ? CY : 0), cost, kind); };
  if (p) { out(z, cy, false, 0, 0); return; }
  if (around < 2) out(z | E, cy, false, 0, 0);
  if (!low) { return; }
  bool nextFree = !last && !(s & (P << 2));
  if (nextFree) { if (!cy) out(z | P << 2, true, false, PC, 1); out(z | P << 2, cy, true, PC, 2); }
  if (!cy) { if (!last) out(z, true, true, PC, 3); if (j > 0 && !(s & (P >> 2))) out(z | P >> 2, true, false, PC, 4); }
  if (R && last) { out(z, cy, false, R->x1, 5); if (!cy) out(z, true, false, R->x2, 5); }
  if (L && j == 0) { out(z, cy, false, PC - L->x2, 5); if (!cy) out(z, true, false, PC - L->x1, 5); }
}
template <class F> static inline void moves(u64 s, int r, int j, F f) {
  mv(s, r, j, m, nullptr, nullptr, [&](u64 y, int c, int k) { f(y, c ? 1 : 0, k); });
}
static void paint(vector<string> &g, int kind, int r, int c, char ch) {
  static const int C[5][3][2] = {{}, {{0,0},{0,1},{1,0}}, {{0,0},{0,1},{1,1}}, {{0,0},{1,0},{1,1}}, {{0,0},{1,0},{1,-1}}};
  for (auto &q : C[kind]) g[r + q[0]][c + q[1]] = ch;
}
struct Strip { // columns [a,b); tab[r*k+j][state]: price to finish from local cell (r,j)
  int a = 0, b = 0, k = 0; Cut L, R; bool half = false; vector<vector<u8>> tab;
  static constexpr int INF = 255;
  void build() {
    k = b - a; size_t N = 1ull << (2 * k + 2); int R_ = half ? n - n / 2 : n, h = n / 2;
    tab.resize(R_ * k + 1); tab[R_ * k].assign(N, INF);
    for (size_t x = 0; x < N / 4; x++) if (half || !(x & 0xAAAAAAAAAAAAAAAAull)) tab[R_ * k][x] = 0;
    for (int t = R_ * k - 1; t >= 0; t--) {
      int r = t / k, j = t % k, f = half && r + 1 < h ? 2 : 1; tab[t].resize(N); const u8 *nx = tab[t + 1].data(); u8 *cu = tab[t].data();
      const Cut *cl = a > 0 ? &L : nullptr, *cr = b < m ? &R : nullptr;
      #pragma omp parallel for schedule(static, 4096)
      for (size_t x = 0; x < N; x++) { int best = 1000;
        mv(x, r, j, k, cl, cr, [&](u64 y, int c, int) { if (nx[y] != INF) best = min(best, (int)nx[y] + f * c); });
        if (best < 1000 && best >= INF) { puts("table overflow"); exit(1); }
        cu[x] = min(best, INF); }
    }
  }
};
static vector<vector<Strip>> bounds, hbounds; static bool useHalf = false;
static void addBound(vector<int> cuts, Cut c) {
  vector<Strip> v; cuts.push_back(m); int a = 0;
  for (int q : cuts) { Strip s; s.a = a; s.b = q; s.L = s.R = c; a = q; v.push_back(s); }
  if (useHalf) { auto w = v; for (auto &s : w) { s.half = true; s.build(); } hbounds.push_back(move(w)); }
  for (auto &s : v) s.build();
  bounds.push_back(move(v));
}
static double rootOf(const vector<Strip> &v) { int s = 0; for (auto &p : v) s += p.tab[0][0]; return s / (double)PC; }
static inline int need1(const vector<Strip> &v, u64 s, int r, int j) {
  int sum = 0;
  for (auto &p : v) {
    size_t x = (s >> (2 * p.a)) & ((1ull << (2 * p.k)) - 1); int q = 0;
    if (j >= p.b) q = p.k; // row finished here
    else if (j >= p.a) { q = j - p.a; x |= (size_t)((s >> (2 * m + 1)) & 1) << (2 * p.k + 1); if (q) x |= (size_t)((s >> (2 * m)) & 1) << (2 * p.k); }
    int c = p.tab[r * p.k + q][x]; if (c == Strip::INF) return 1000000;
    sum += c;
  }
  return sum;
}
static inline int need(u64 s, int t, int stopAt) {
  int r = t / m, j = t % m, best = 0;
  for (auto &v : bounds) { int sum = need1(v, s, r, j), l = (sum + PC - 1) / PC; if (l > best) best = l; if (best >= stopAt) return best; }
  return best;
}
// Halving, see ijam.cpp: a solution with <= T pieces can be flipped so that 2U + X <= T. Used while the frontier is
// at or above the start of row h-1, where every piece placed so far lies in the top h rows and counts 2.
static inline bool halfOK(u64 s, int t, int g, int T) {
  if (t > (n / 2 - 1) * m) return true;
  int room = (T - 2 * g) * PC; if (room < 0) return false;
  for (auto &v : hbounds) if (need1(v, s, t / m, t % m) > room) return false;
  return true;
}
static inline u64 mirror(u64 s) { u64 y = 0; for (int c = 0; c < m; c++, s >>= 2) y = y << 2 | (s & 3); return y; }
static void setup() {
  int K = getenv("K") ? atoi(getenv("K")) : 9; Cut c;
  if (m <= K) { addBound({}, c); return; }
  if (getenv("AT")) { char *q = strdup(getenv("AT")); for (char *g = strtok(q, ";"), *sv; g; g = strtok(0, ";")) { vector<int> v; char *g2 = strdup(g); for (char *w = strtok_r(g2, ",", &sv); w; w = strtok_r(0, ",", &sv)) v.push_back(atoi(w)); addBound(v, c); } return; }
  if (m <= 2 * K) { int h = m / 2; addBound({h}, c); if (m != 2 * h) addBound({m - h}, c); }
  else addBound({K, m - K}, c);
}
#define PROG "vjam"
#include "engine.h"
