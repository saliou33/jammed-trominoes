// reachm M W P ITERS STOP [MAXSTATES_M] : sparsest jammed 1 x M packing on the plane folded by (W,-P), 0<P<W, gcd 1. Right = +P, down = +W on whole numbers.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int M, W, P, Q; u64 FULL;  // Q = M-1. Column j holds 2Q bits: bit i < Q: cell n+j-(i+1)W is empty; bit Q+i: cell n+j+iW is already covered.
inline u64 col(u64 s, int j) { return s >> (2 * Q * j) & FULL; }
inline bool maybe(u64 s, int off) { if (off < 0) { int i = (-off + W - 1) / W - 1; return i < Q && (col(s, off + (i + 1) * W) >> i & 1); } int i = off / W; return i >= Q || !(col(s, off - i * W) >> (Q + i) & 1); }
// an old empty cell still matters only if some window of M cells holding it and at least one undecided cell could still stay empty
u64 canon(u64 s) { u64 keep = ~0ull; for (int j = 0; j < W; j++) { u64 q = col(s, j); for (int i = 0; i < Q; i++) if (q >> i & 1) { int x = j - (i + 1) * W; bool r = false;
      for (int d : {W, P}) for (int k = 0; k < M - 1 && !r; k++) { int a = x - k * d; if (a + (M - 1) * d < 0) break; bool ok = true; for (int m = 0; m < M && ok; m++) ok = maybe(s, a + m * d); r = ok; }
      if (!r) keep &= ~(1ull << (2 * Q * j + i)); } } return s & keep; }
inline u64 adv(u64 s, bool e, bool vert) { u64 q = s & FULL, lowm = (1ull << Q) - 1, pa = q & lowm, fu = q >> Q; pa = (pa << 1 | (e ? 1 : 0)) & lowm; fu >>= 1; if (vert) fu = lowm; return canon(s >> (2 * Q) | (pa | fu << Q) << (2 * Q * (W - 1))); }
const u64 C1_ = 0;
inline bool isC(u64 s) { return s >> Q & 1; }
int moves(u64 s, u64 *o, char *ch, int *c) { int k = 0; if (isC(s)) { o[0] = adv(s, false, false); ch[0] = 'o'; c[0] = 0; return 1; }
  bool ve = true, he = true; for (int i = 1; i < M; i++) ve = ve && maybe(s, -i * W), he = he && maybe(s, -i * P); if (!ve && !he) o[k] = adv(s, true, false), ch[k] = '.', c[k++] = 0;
  u64 fu = (s & FULL) >> Q; if (!fu) o[k] = adv(s, false, true), ch[k] = 'V', c[k++] = M;
  bool ok = true; for (int i = 1; i < M; i++) ok = ok && maybe(s, i * P); if (ok) { u64 t = s; for (int i = 1; i < M; i++) { int f = i * P, r = f / W; t |= 1ull << (2 * Q * (f - r * W) + Q + r); } o[k] = adv(t, false, false); ch[k] = 'H'; c[k++] = M; } return k; }
int main(int c, char **v) { M = atoi(v[1]); Q = M - 1; FULL = (1ull << 2 * Q) - 1; W = atoi(v[2]), P = atoi(v[3]); int it = atoi(v[4]); double stop = atof(v[5]); u64 cap = (c > 6 ? atof(v[6]) : 60) * 1e6; if (2 * Q * W > 64) return 3; double t0 = omp_get_wtime();
  size_t H = 1; while (H < cap * 3 / 2) H *= 2; vector<u32> h(H, 0); vector<u64> st; st.reserve(cap); st.push_back(0); const u32 NO = ~0u; vector<u32> ed;
  auto find = [&](u64 s) -> u32 { size_t i = (s * 0x9E3779B97F4A7C15ull ^ (s * 0x9E3779B97F4A7C15ull >> 31)) & (H - 1); while (h[i]) { if (st[h[i] - 1] == s) return h[i] - 1; i = (i + 1) & (H - 1); } h[i] = st.size() + 1; st.push_back(s); return st.size() - 1; };
  h[0] = 1; u64 o[3]; char ch[3]; int cs[3];
  for (size_t x = 0; x < st.size(); x++) { int k = moves(st[x], o, ch, cs); u32 e[3] = {NO, NO, NO}; for (int i = 0; i < k; i++) e[ch[i] == 'V' ? 1 : ch[i] == 'H' ? 2 : 0] = find(o[i]); ed.insert(ed.end(), e, e + 3);
    if (st.size() > cap) { printf("END w %d p %d: more than %.0f M states, given up\n", W, P, cap / 1e6); return 2; } }
  size_t N = st.size(); printf("w %d p %d: %zu states, %.0f s\n", W, P, N, omp_get_wtime() - t0); fflush(stdout); vector<u32>().swap(h);
  // states from which every way ends in a dead end are cut (repeat until nothing changes)
  vector<char> dead(N, 0); for (bool ch2 = true; ch2;) { ch2 = false; for (size_t x = N; x-- > 0;) if (!dead[x]) { bool live = false; for (int i = 0; i < 3; i++) { u32 &y = ed[3 * x + i]; if (y != NO && dead[y]) y = NO; if (y != NO) live = true; } if (!live) dead[x] = 1, ch2 = true; } }
  vector<float> A(N, 0), B(N); float lo = 0, hi = 9, blo = 0; double bm = 9; size_t bl = 0; mt19937_64 rng(1); int t = 0;
  auto pattern = [&]() { for (int s = 0; s < 300; s++) { u32 x = rng() % N; if (dead[x]) continue; int k = 0; auto step = [&](u32 x) { float b = 1e9; u32 z = 0; for (int i = 0; i < 3; i++) { u32 y = ed[3ull * x + i]; if (y != NO && A[y] + (i ? M : 0) < b) b = A[y] + (i ? M : 0), z = y, k = i; } return z; };
      for (int i = 0; i < 3000; i++) x = step(x);
      u32 a = x; long len = 1, lim = 1; x = step(x); while (x != a && len < 300000) { if (len == lim) a = x, lim *= 2, len = 0; x = step(x); len++; } if (x != a) continue; string q; long m = 0;
      for (long i = 0; i < len; i++) { bool cov = isC(st[x]); x = step(x); q += k ? (k == 1 ? 'V' : 'H') : cov ? 'o' : '.'; m += k ? M : 0; }
      double z = m / (double)len; if (z < bm - 1e-12) { bm = z; bl = len; printf("FOUND w %d p %d round %d: %ld/%ld = %.6f %s\n", W, P, t, m, len, z, q.c_str()); fflush(stdout); } } };
  for (; t < it && hi - lo > 3e-5; t++) { lo = 1e9; hi = -1e9;
    #pragma omp parallel for reduction(min : lo) reduction(max : hi) schedule(static)
    for (size_t x = 0; x < N; x++) { float b = 1e9; for (int i = 0; i < 3; i++) { u32 y = ed[3 * x + i]; if (y != NO) b = min(b, A[y] + (i ? M : 0)); } if (dead[x]) continue; lo = min(lo, b - A[x]); hi = max(hi, b - A[x]); B[x] = 0.5f * (b + A[x]); }
    float z = B[0]; for (size_t x = 0; x < N; x++) A[x] = B[x] - z; blo = max(blo, lo); if (t % 200 == 199) pattern(); if (blo > stop) break; }
  pattern(); printf("END w %d p %d rounds %d: smallest share in [%.6f, %.6f], best pattern %.6f length %zu, %.0f s\n", W, P, t, blo, hi, bm, bl, omp_get_wtime() - t0); }
