// Faster pricing for wider strips: the row is filled cell by cell, remembering the last label(s) (G = 2 or 3).
// psi[c][h][l] = price of giving column c the label l after history h. Labels as in price.cpp.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std; typedef uint32_t u32; typedef uint8_t u8;
static int k, G, H, H0; static u32 N, p5[12]; static vector<float> V, A, B; static vector<u8> pol; static int nh[80][8], ok[80][5];
static const int DN[8] = {1, 2, 4, 3, 0, 0, 0, 0};
static bool isE(int l) { return l < 2; }
extern "C" {
int hist() { return H; }
void okm(int *o) { memcpy(o, ok, sizeof(int) * 5 * H); }
int start() { return H0; }
void nexth(int *o) { memcpy(o, nh, sizeof(int) * 8 * H); }
void init(int k_, int G_) {
  k = k_; G = G_; p5[0] = 1; for (int i = 1; i < 12; i++) p5[i] = p5[i - 1] * 5; N = p5[k];
  H = G == 2 ? 10 : 64; H0 = G == 2 ? 4 : 4 * 8 + 4; // start: as after a finished vertical piece
  for (int h = 0; h < H; h++) { // history -> last label, run of empties, allowed labels per digit
    int last = G == 2 ? (h < 8 ? h : h - 8) : h % 8, run = !isE(last) ? 0 : G == 2 ? (h < 8 ? 1 : 2) : isE(h / 8) ? 2 : 1;
    for (int l = 0; l < 8; l++) nh[h][l] = G == 3 ? last * 8 + l : isE(l) && run >= 1 ? 8 + l : l;
    for (int d = 0; d < 5; d++) { int m;
      if (last == 5 || last == 6) m = d < 3 ? 1 << (last + 1) : 0;
      else if (d == 4) m = 1 << 3; else if (d == 3) m = 1 << 4;
      else { m = 1 << 2 | 1 << 5; if (run < 2 && d < 2) m |= 1 << d; }
      ok[h][d] = m; } }
  V.assign(N, 0); A.assign((size_t)N * H, 0); B = A; pol.assign((size_t)N * H * k, 0);
}
// one backward row; returns min and max of TV - V; writes 0.5(V+TV) into V when upd. Layout A[h][s], vectorised over
// the columns below c (already-chosen digits of lower columns vary fastest).
static void row(const float *psi, bool pl, float &lo, float &hi, bool upd) {
  float a = 1e9, b = -1e9;
  #pragma omp parallel
  {
    #pragma omp for schedule(static)
    for (int h = 0; h < H; h++) memcpy(&A[(size_t)h * N], V.data(), N * 4);
    for (int c = k - 1; c >= 0; c--) { const float *ps = psi + (size_t)c * H * 8; u32 q = p5[c], outer = N / (5 * q);
      #pragma omp for schedule(static) collapse(2)
      for (int h = 0; h < H; h++) for (u32 o = 0; o < outer; o++) { if (c == 0 && h != H0) continue;
        for (int d = 0; d < 5; d++) { float *__restrict y = &B[(size_t)h * N + (size_t)(o * 5 + d) * q]; u8 *__restrict po = &pol[((size_t)c * H + h) * N + (size_t)(o * 5 + d) * q];
          for (u32 i = 0; i < q; i++) y[i] = 1e9f;
          int m = ok[h][d]; if (c == 0 && d < 3) m |= 1 << 6 | 1 << 7;
          for (; m; m &= m - 1) { int l = __builtin_ctz(m); float w = ps[h * 8 + l]; const float *__restrict x = &A[(size_t)nh[h][l] * N + (size_t)(o * 5 + DN[l]) * q];
            if (pl) { for (u32 i = 0; i < q; i++) if (x[i] + w < y[i]) { y[i] = x[i] + w; po[i] = l; } }
            else for (u32 i = 0; i < q; i++) y[i] = min(y[i], x[i] + w); } } }
      #pragma omp single
      swap(A, B);
    }
    #pragma omp for reduction(min : a) reduction(max : b) schedule(static)
    for (u32 s = 0; s < N; s++) { float q = A[(size_t)H0 * N + s], dl = q - V[s]; a = min(a, dl); b = max(b, dl); B[s] = 0.5f * (V[s] + q); }
  }
  lo = a; hi = b; if (upd) { float z = B[0]; for (u32 s = 0; s < N; s++) V[s] = B[s] - z; }
}
double solve(const float *psi, int iters, double tol, double *hi_, u32 *cyc, int *lens, int maxc, int maxlen, int *nc) {
  float lo = 0, hi = 0; for (int t = 0; t < iters; t++) { row(psi, false, lo, hi, true); if (hi - lo < tol) break; }
  row(psi, true, lo, hi, false); *hi_ = hi;
  vector<u32> nx(N), wd(N); vector<float> co(N);
  #pragma omp parallel for
  for (u32 s = 0; s < N; s++) { u32 x = s, w = 0; int h = H0; float q = 0; for (int c = 0; c < k; c++) { int l = pol[((size_t)c * H + h) * N + x], d = x / p5[c] % 5; q += psi[(size_t)c * H * 8 + h * 8 + l]; x += (DN[l] - d) * p5[c]; w |= (u32)l << (3 * c); h = nh[h][l]; } nx[s] = x; wd[s] = w; co[s] = q; }
  vector<u32> col(N, 0); vector<pair<float, u32>> f; int n = 0; long pos = 0;
  for (u32 s = 0; s < N; s++) if (!col[s]) { u32 x = s; while (!col[x]) { col[x] = s + 1; x = nx[x]; } if (col[x] == s + 1) { double m = 0; int L = 0; u32 y = x; do { m += co[y]; L++; y = nx[y]; } while (y != x); f.push_back({(float)(m / L), x}); } }
  sort(f.begin(), f.end());
  for (auto &g : f) { if (n >= maxc) break; vector<u32> q; u32 y = g.second; do { q.push_back(wd[y]); y = nx[y]; } while (y != g.second); if ((long)q.size() > maxlen - pos) break; memcpy(cyc + pos, q.data(), q.size() * 4); pos += q.size(); lens[n++] = q.size(); }
  *nc = n; return lo;
}
void getV(double *o) { for (u32 s = 0; s < N; s++) o[s] = V[s]; }
}
