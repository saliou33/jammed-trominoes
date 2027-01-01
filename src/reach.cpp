// reach W P ITERS STOP [MAXSTATES_M] : sparsest jammed 1 x 3 packing on the plane folded by (W,-P), 0<P<W, gcd 1. Right = +P, down = +W on whole numbers.
// Only states that can be reached are stored. State, 4 bits per column j (next cell n+j): a = cell n+j-W empty, b = cell n+j-2W empty,
// c1 = cell n+j already covered, c2 = cell n+j+W already covered. Bits that can no longer matter are cleared.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int W, P; const u64 A_ = 1, B_ = 2, C1 = 4, C2 = 8;
inline u64 g(u64 s, int j) { return s >> (4 * j); }
inline bool empK(u64 s, int off) { return off >= -W ? g(s, off + W) & A_ : g(s, off + 2 * W) & B_; }             // off<0, known cell
inline bool covF(u64 s, int off) { return off < W ? g(s, off) & C1 : off < 2 * W ? g(s, off - W) & C2 : false; }  // off>=0
inline bool maybe(u64 s, int off) { return off < 0 ? empK(s, off) : !covF(s, off); }
u64 canon(u64 s) { u64 keep = ~0ull; for (int j = 0; j < W; j++) { u64 q = g(s, j);
    if (q & A_) { int m = j - W; bool r = !(q & C1) && (!(q & C2) || (q & B_)); if (!r && m + 2 * P >= 0) r = maybe(s, m + P) && maybe(s, m + 2 * P);
      if (!r && m + P >= 0 && m - P >= -2 * W) r = empK(s, m - P) && maybe(s, m + P); if (!r) keep &= ~(A_ << (4 * j)); }
    if (q & B_) { int m = j - 2 * W; bool r = (q & A_) && !(q & C1); if (!r && m + 2 * P >= 0) r = maybe(s, m + P) && maybe(s, m + 2 * P); if (!r) keep &= ~(B_ << (4 * j)); } }
  return s & keep; }
// next state after deciding cell n: e = empty?, extra covers already set in s for cells > n
inline u64 shift(u64 s, bool e) { u64 q = s & 15, t = s >> 4; u64 nq = (e ? A_ : 0) | (q & A_ ? B_ : 0) | (q & C2 ? C1 : 0); return canon(t | nq << (4 * (W - 1))); }
int moves(u64 s, u64 *o, char *ch, int *c) { int k = 0; if (s & C1) { o[0] = shift(s, false); ch[0] = 'o'; c[0] = 0; return 1; }
  if (!((s & A_) && (s & B_)) && !(empK(s, -P) && empK(s, -2 * P))) o[k] = shift(s, true), ch[k] = '.', c[k++] = 0;
  if (!(s & C2)) { u64 q = s & 15, t = s >> 4, nq = (q & A_ ? B_ : 0) | C1 | C2; o[k] = canon(t | nq << (4 * (W - 1))); ch[k] = 'V'; c[k++] = 3; }
  if (!covF(s, P) && !covF(s, 2 * P)) { u64 t = s; for (int f : {P, 2 * P}) t |= f < W ? C1 << (4 * f) : C2 << (4 * (f - W)); o[k] = shift(t, false); ch[k] = 'H'; c[k++] = 3; }
  return k; }
int main(int c, char **v) { W = atoi(v[1]), P = atoi(v[2]); int it = atoi(v[3]); double stop = atof(v[4]); u64 cap = (c > 5 ? atof(v[5]) : 60) * 1e6; double t0 = omp_get_wtime();
  size_t H = 1; while (H < cap * 3 / 2) H *= 2; vector<u32> h(H, 0); vector<u64> st; st.reserve(cap); st.push_back(0); const u32 NO = ~0u; vector<u32> ed;
  auto find = [&](u64 s) -> u32 { size_t i = (s * 0x9E3779B97F4A7C15ull ^ (s * 0x9E3779B97F4A7C15ull >> 31)) & (H - 1); while (h[i]) { if (st[h[i] - 1] == s) return h[i] - 1; i = (i + 1) & (H - 1); } h[i] = st.size() + 1; st.push_back(s); return st.size() - 1; };
  h[0] = 1; u64 o[3]; char ch[3]; int cs[3];
  for (size_t x = 0; x < st.size(); x++) { int k = moves(st[x], o, ch, cs); u32 e[3] = {NO, NO, NO}; for (int i = 0; i < k; i++) e[ch[i] == 'V' ? 1 : ch[i] == 'H' ? 2 : 0] = find(o[i]); ed.insert(ed.end(), e, e + 3);
    if (st.size() > cap) { printf("END w %d p %d: more than %.0f M states, given up\n", W, P, cap / 1e6); return 2; } }
  size_t N = st.size(); printf("w %d p %d: %zu states, %.0f s\n", W, P, N, omp_get_wtime() - t0); fflush(stdout); vector<u32>().swap(h);
  // states from which every way ends in a dead end are cut (repeat until nothing changes)
  vector<char> dead(N, 0); for (bool ch2 = true; ch2;) { ch2 = false; for (size_t x = N; x-- > 0;) if (!dead[x]) { bool live = false; for (int i = 0; i < 3; i++) { u32 &y = ed[3 * x + i]; if (y != NO && dead[y]) y = NO; if (y != NO) live = true; } if (!live) dead[x] = 1, ch2 = true; } }
  vector<float> A(N, 0), B(N); float lo = 0, hi = 9, blo = 0; double bm = 9; size_t bl = 0; mt19937_64 rng(1); int t = 0;
  auto pattern = [&]() { for (int s = 0; s < 300; s++) { u32 x = rng() % N; if (dead[x]) continue; int k = 0; auto step = [&](u32 x) { float b = 1e9; u32 z = 0; for (int i = 0; i < 3; i++) { u32 y = ed[3ull * x + i]; if (y != NO && A[y] + (i ? 3 : 0) < b) b = A[y] + (i ? 3 : 0), z = y, k = i; } return z; };
      for (int i = 0; i < 3000; i++) x = step(x);
      u32 a = x; long len = 1, lim = 1; x = step(x); while (x != a && len < 300000) { if (len == lim) a = x, lim *= 2, len = 0; x = step(x); len++; } if (x != a) continue; string q; long m = 0;
      for (long i = 0; i < len; i++) { bool cov = st[x] & C1; x = step(x); q += k ? (k == 1 ? 'V' : 'H') : cov ? 'o' : '.'; m += k ? 3 : 0; }
      double z = m / (double)len; if (z < bm - 1e-12) { bm = z; bl = len; printf("FOUND w %d p %d round %d: %ld/%ld = %.6f %s\n", W, P, t, m, len, z, q.c_str()); fflush(stdout); } } };
  for (; t < it && hi - lo > 3e-5; t++) { lo = 1e9; hi = -1e9;
    #pragma omp parallel for reduction(min : lo) reduction(max : hi) schedule(static)
    for (size_t x = 0; x < N; x++) { float b = 1e9; for (int i = 0; i < 3; i++) { u32 y = ed[3 * x + i]; if (y != NO) b = min(b, A[y] + (i ? 3 : 0)); } if (dead[x]) continue; lo = min(lo, b - A[x]); hi = max(hi, b - A[x]); B[x] = 0.5f * (b + A[x]); }
    float z = B[0]; for (size_t x = 0; x < N; x++) A[x] = B[x] - z; blo = max(blo, lo); if (t % 200 == 199) pattern(); if (blo > stop) break; }
  pattern(); printf("END w %d p %d rounds %d: smallest share in [%.6f, %.6f], best pattern %.6f length %zu, %.0f s\n", W, P, t, blo, hi, bm, bl, omp_get_wtime() - t0); }
