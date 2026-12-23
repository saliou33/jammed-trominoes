// Pricing step for the density lower bound (see density/README.md). Library called from bound.py.
// A strip of k columns of a jammed straight-tromino packing, read row by row. Label of a cell:
//  0 empty, cell above covered   1 empty, cell above empty   2,3,4 top/middle/bottom cell of a vertical piece
//  5,6,7 first/second/third cell of a horizontal piece
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std; typedef uint32_t u32;
static int k; static u32 NS; static vector<u32> off, word, nxt; static vector<double> V, W; static vector<u32> pol;
static const int DN[8] = {1, 2, 4, 3, 0, 0, 0, 0}; // digit of the column after this label
static u32 p5[12];
static void rec(const int *d, int c, u32 w, u32 s2, int run) {
  if (c == k) { word.push_back(w); nxt.push_back(s2); return; }
  auto put = [&](int l, int r) { rec(d, c + 1, w | (u32)l << (3 * c), s2 + DN[l] * p5[c], r); };
  if (d[c] == 4) { put(3, 0); return; }
  if (d[c] == 3) { put(4, 0); return; }
  if (d[c] < 2 && run < 2) put(d[c] == 0 ? 0 : 1, run + 1);
  put(2, 0);
  auto fr = [&](int i) { return i >= k || d[i] < 3; };
  auto hor = [&](int first) { // piece whose cell number `first` (0,1,2) is at column c
    int e = min(k, c + 3 - first); for (int i = c; i < e; i++) if (!fr(i)) return;
    u32 w2 = w; for (int i = c; i < e; i++) w2 |= (u32)(5 + first + i - c) << (3 * i);
    rec(d, e, w2, s2, 0); };
  hor(0); if (c == 0) { hor(1); hor(2); }
}
extern "C" {
long init(int k_) {
  k = k_; p5[0] = 1; for (int i = 1; i < 12; i++) p5[i] = p5[i - 1] * 5; NS = p5[k]; off.assign(1, 0); word.clear(); nxt.clear();
  for (u32 s = 0; s < NS; s++) { int d[12]; for (int i = 0; i < k; i++) d[i] = s / p5[i] % 5; rec(d, 0, 0, 0, 0); off.push_back(word.size()); }
  V.assign(NS, 0); W.assign(NS, 0); pol.assign(NS, 0); return word.size();
}
void edges(u32 *o, u32 *w, u32 *n) { memcpy(o, off.data(), off.size() * 4); memcpy(w, word.data(), word.size() * 4); memcpy(n, nxt.data(), nxt.size() * 4); }
// cost[word]; returns lower bound; cycles written as lists of words (cyc, lens), at most maxc cycles
double solve(const float *cost, int iters, double tol, double *hi_, u32 *cyc, int *lens, int maxc, int maxlen, int *nc) {
  double lo = -1e9, hi = 1e9;
  for (int t = 0; t < iters; t++) {
    lo = 1e9; hi = -1e9;
    #pragma omp parallel for reduction(min : lo) reduction(max : hi) schedule(static, 256)
    for (u32 s = 0; s < NS; s++) { double b = 1e18; u32 a = 0;
      for (u32 e = off[s]; e < off[s + 1]; e++) { double q = cost[word[e]] + V[nxt[e]]; if (q < b) { b = q; a = e; } }
      pol[s] = a; double dl = b - V[s]; lo = min(lo, dl); hi = max(hi, dl); W[s] = 0.5 * (V[s] + b); }
    double z = W[0]; for (u32 s = 0; s < NS; s++) V[s] = W[s] - z;
    if (hi - lo < tol) break;
  }
  *hi_ = hi; vector<int> col(NS, 0); int n = 0; long pos = 0; vector<pair<double, u32>> found;
  for (u32 s = 0; s < NS; s++) if (!col[s]) { u32 x = s; while (!col[x]) { col[x] = s + 1; x = nxt[pol[x]]; }
      if (col[x] == (int)s + 1) { double m = 0; int L = 0; u32 y = x; do { m += cost[word[pol[y]]]; L++; y = nxt[pol[y]]; } while (y != x); found.push_back({m / L, x}); } }
  sort(found.begin(), found.end());
  for (auto &f : found) { if (n >= maxc) break; u32 y = f.second; int L = 0; vector<u32> q; do { q.push_back(word[pol[y]]); L++; y = nxt[pol[y]]; } while (y != f.second);
    if (L > maxlen - pos) break; memcpy(cyc + pos, q.data(), L * 4); pos += L; lens[n++] = L; }
  *nc = n; return lo;
}
void getV(double *o) { memcpy(o, V.data(), NS * 8); }
void setV(const double *o) { memcpy(V.data(), o, NS * 8); }
}
