// ijam: fewest straight trominoes that jam an n x m board (USAMO 2002/6, OEIS A226918 when n = m).
// Cell-by-cell dynamic programme over a frontier of m columns, with pruning by strip lower bounds.
//   ijam beam n m WIDTH      -> best layout found (upper bound, printed as a witness)
//   ijam prove n m T LOG2CAP DIR -> is there a layout with <= T pieces? exact; "NONE" proves min > T, "MIN" gives the minimum
// n rows, m columns (frontier = one row, m <= 18).
// Column digit (3 bits): 0,1,2 = that many empty cells at the end of the column so far;
//                        3 = next cell already covered; 4 = next two cells already covered.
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
enum { FULL1 = 3, FULL2 = 4 };
static int n, m;
static inline int dig(u64 s, int j) { return (s >> (3 * j)) & 7; }
static inline u64 setd(u64 s, int j, u64 d) { return (s & ~(7ull << (3 * j))) | (d << (3 * j)); }
static inline bool isE(int d) { return d < 3; }
static inline bool emp(int d) { return d == 1 || d == 2; }

// all moves at cell (r,j); calls f(newstate, piececost, kind)
template <class F> static inline void moves(u64 s, int r, int j, F f) {
  int d = dig(s, j);
  if (d == FULL1) { f(setd(s, j, 0), 0, 0); return; }
  if (d == FULL2) { f(setd(s, j, FULL1), 0, 0); return; }
  if (d < 2 && !(j >= 2 && emp(dig(s, j - 1)) && emp(dig(s, j - 2)))) f(setd(s, j, d + 1), 0, 0);
  if (r + 2 < n) f(setd(s, j, FULL2), 1, 1);
  if (j + 2 < m && isE(dig(s, j + 1)) && isE(dig(s, j + 2)))
    f(setd(setd(setd(s, j, 0), j + 1, FULL1), j + 2, FULL1), 1, 2);
}

// Strip relaxation. The board is cut into vertical strips. Inside a strip all rules hold; at a cut
// they are relaxed: a horizontal piece may stick out of the strip, and nothing checks empty triples
// that cross the cut. A cut carries prices (Lagrange multipliers) that keep the sum a lower bound:
//   piece crossing with 1 (2) cells on the left: left pays x1 (x2), right pays PC-x1 (PC-x2);
// These prices are the best found (others, and prices on the empty cells next to a cut, gave weaker bounds).
struct Cut { int x1 = 1, x2 = 2; };
static const int PC = 3; // price units per piece
struct Strip { // columns [a,b)
  int a = 0, b = 0, k = 0; Cut L, R; size_t N = 0; vector<vector<u8>> tab; // tab[r*k+j][idx5]: cost to finish from local cell (r,j)
  static constexpr int INF = 255;
  // half mode (see 'Halving' below): pieces inside the top h rows cost 2, other pieces touching the top h rows or
  // the middle row of an odd board cost 1, the rest 0; the table stops after row R (exclusive) where the rest is free.
  bool half = false;
  void build() {
    int R_ = half ? n - n / 2 : n, h = n / 2;
    k = b - a; N = 1; for (int i = 0; i < k; i++) N *= 5;
    tab.resize(R_ * k + 1);
    vector<u32> p5(k + 1, 1); for (int i = 1; i <= k; i++) p5[i] = p5[i - 1] * 5;
    tab[R_ * k].assign(N, 0);
    #pragma omp parallel for
    for (size_t x = 0; x < N; x++) { size_t y = x; for (int i = 0; i < k; i++, y /= 5) if (y % 5 > 2 && !half) { tab[R_ * k][x] = INF; break; } }
    for (int t = R_ * k - 1; t >= 0; t--) {
      int r = t / k, j = t % k, hc = !half || r >= h ? 1 : 2, vc = !half || r + 2 >= h ? 1 : 2; tab[t].resize(N); const u8 *nx = tab[t + 1].data(); u8 *cu = tab[t].data();
      #pragma omp parallel for schedule(static, 4096)
      for (size_t x = 0; x < N; x++) {
        auto Dy = [&](size_t y, int i) { return (int)(y / p5[i] % 5); };
        auto D = [&](int i) { return Dy(x, i); };
        int d = D(j); int best = 1000; size_t z = x - d * (size_t)p5[j];
        auto up = [&](size_t y, int c) {
          if (nx[y] == INF) return;
          int v = (int)nx[y] + c;
          if (v < best) best = v; };
        if (d == 3) up(z, 0); else if (d == 4) up(z + 3 * p5[j], 0);
        else {
          if (d < 2 && !(j >= 2 && emp(D(j - 1)) && emp(D(j - 2)))) up(z + (d + 1) * p5[j], 0);
          if (r + 2 < n) up(z + 4 * p5[j], vc * PC);
          bool e1 = j + 1 < k && isE(D(j + 1)), e2 = j + 2 < k && isE(D(j + 2));
          auto to1 = [&](size_t y, int i) { return y - D(i) * (size_t)p5[i] + 3 * (size_t)p5[i]; };
          if (e1 && e2) up(to1(to1(z, j + 1), j + 2), hc * PC);
          if (b < m) { if (j == k - 1) up(z, hc * R.x1); if (j == k - 2 && e1) up(to1(z, j + 1), hc * R.x2); }
          if (a > 0 && j == 0) { up(z, hc * (PC - L.x2)); if (e1) up(to1(z, 1), hc * (PC - L.x1)); }
        }
        if (best < 1000 && best >= INF) { puts("table overflow"); exit(1); }
        cu[x] = min(best, INF);
      }
    }
  }
};
// digit conversion: 4 packed digits (12 bits) -> base 5
static u16 c4[4096];
static vector<vector<Strip>> bounds, hbounds;
static bool useHalf = false;
static void addBound(vector<int> cuts, Cut c) { // cuts: increasing positions 0 < c < m
  vector<Strip> v; cuts.push_back(m); int a = 0;
  for (int q : cuts) { Strip s; s.a = a; s.b = q; s.L = s.R = c; a = q; v.push_back(s); }
  if (useHalf) { auto w = v; for (auto &s : w) { s.half = true; s.build(); } hbounds.push_back(move(w)); }
  for (auto &s : v) s.build();
  bounds.push_back(move(v));
}
static double rootOf(const vector<Strip> &v) { int s = 0; for (auto &p : v) s += p.tab[0][0]; return s / (double)PC; }
static inline size_t sub5(u64 s, int a, int k) {
  s >>= 3 * a; size_t x = c4[s & ((k >= 4) ? 4095 : (1 << (3 * k)) - 1)];
  if (k > 4) { u64 h = (s >> 12); int q = k - 4; x += 625 * (size_t)c4[h & ((q >= 4) ? 4095 : (1 << (3 * q)) - 1)];
    if (q > 4) x += 390625 * (size_t)c4[(h >> 12) & ((1 << (3 * (q - 4))) - 1)]; }
  return x;
}
// lower bound (in price units) on what is still to be placed when the next cell is t; >= 1e6 if impossible
static inline int need1(const vector<Strip> &v, u64 s, int r, int j) {
  int sum = 0;
  for (auto &p : v) {
    int q = j <= p.a ? 0 : min(j - p.a, p.k); int c = p.tab[r * p.k + q][sub5(s, p.a, p.k)];
    if (c == Strip::INF) return 1000000;
    sum += c;
  }
  return sum;
}
static inline int need(u64 s, int t, int stopAt) { // in pieces
  int r = t / m, j = t % m, best = 0;
  for (auto &v : bounds) { int sum = need1(v, s, r, j), l = sum <= 0 ? 0 : (sum + PC - 1) / PC; if (l > best) best = l; if (best >= stopAt) return best; }
  return best;
}
// Halving. Let h = floor(n/2), U (D) = pieces lying in the top (bottom) h rows, X = the others. Turning the board
// upside down swaps U and D, so if a layout with <= T pieces exists, one exists with U <= D, hence 2U + X <= T.
// While the frontier is in the top h rows this is a second, much tighter test. All pieces placed so far count 2
// except the vertical ones reaching row h, and those can be read off the state.
static inline bool halfOK(u64 s, int t, int g, int T) {
  int h = n / 2, r = t / m, j = t % m; if (r >= h && !(r == h && j == 0)) return true;
  int X = 0;
  if (r == h) { for (int c = 0; c < m; c++) X += !isE(dig(s, c)); }
  else if (r == h - 1) { for (int c = 0; c < m; c++) X += c < j ? !isE(dig(s, c)) : dig(s, c) == FULL2; }
  else if (r == h - 2) { for (int c = 0; c < j; c++) X += dig(s, c) == FULL2; }
  int room = (T - 2 * g + X) * PC; if (room < 0) return false;
  for (auto &v : hbounds) if (need1(v, s, r, j) > room) return false;
  return true;
}
static inline u64 mirror(u64 s) { u64 y = 0; for (int c = 0; c < m; c++, s >>= 3) y = y << 3 | (s & 7); return y; }
static void setup() {
  for (int x = 0; x < 4096; x++) { int y = 0, p = 1; for (int i = 0; i < 4; i++, p *= 5) y += min(4, (x >> (3 * i)) & 7) * p; c4[x] = y; }
  int K = getenv("K") ? atoi(getenv("K")) : 8; Cut c;
  if (m <= K) { addBound({}, c); return; }
  if (getenv("AT")) { vector<int> v; char *q = strdup(getenv("AT")); for (char *w = strtok(q, ","); w; w = strtok(0, ",")) v.push_back(atoi(w)); addBound(v, c); return; }
  if (m <= 2 * K) { int h = m / 2; addBound({h}, c); if (m - h <= K && m != 2 * h) { addBound({m - h}, c); } if (m == 2 * h && h + 1 <= K) { addBound({h - 1}, c); addBound({h + 1}, c); } }
  else addBound({K, m - K}, c);
}
static void paint(vector<string> &g, int kind, int r, int c, char ch) { for (int q = 0; q < 3; q++) (kind == 1 ? g[r + q][c] : g[r][c + q]) = ch; }
#define PROG "ijam"
#include "engine.h"
