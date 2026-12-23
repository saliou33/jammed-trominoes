// helixm M W ITERS: helixf.cpp for 1 x M pieces. Column digit: 0..M-1 empty cells above; M-1+k = next k cells covered.
// Prints bounds on the smallest covered share among packings that repeat under the shift (W,-1), and a best pattern.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std; typedef uint32_t u32;
int main(int c, char **v) {
  const int M = atoi(v[1]), w = atoi(v[2]), it = atoi(v[3]), Bs = 2 * M - 1; size_t N = 1; for (int i = 0; i < w; i++) N *= Bs; const size_t T = N / Bs; vector<float> A(N, 0), B(N);
  auto mv = [&](size_t x, auto up) { int d = x % Bs; size_t r = x / Bs; if (d >= M) { up(d == M ? r : r + (d - 1) * T, 0, 'o'); return; }
    bool full = true; size_t t = x; size_t q = T; for (int i = 0; i < M - 1 && full; i++, q /= Bs) { int e = t / q % Bs; if (e == 0 || e >= M) full = false; }
    if (d < M - 1 && !full) up(r + (d + 1) * T, 0, '.');
    up(r + (2 * M - 2) * T, M, 'V'); size_t y = r, p = 1; bool ok = true; for (int i = 0; i < M - 1 && ok; i++, p *= Bs) { int e = r / p % Bs; if (e >= M) ok = false; y += (M - e) * p; } if (ok) up(y, M, 'H'); };
  float lo = 0, hi = 9;
  for (int t = 0; t < it && hi - lo > 3e-5; t++) { lo = 1e9; hi = -1e9;
    #pragma omp parallel for reduction(min : lo) reduction(max : hi) schedule(static)
    for (size_t x = 0; x < N; x++) { float b = 1e9; mv(x, [&](size_t y, int k, char) { b = min(b, A[y] + k); }); lo = min(lo, b - A[x]); hi = max(hi, b - A[x]); B[x] = 0.5f * (b + A[x]); }
    float z = B[0];
    #pragma omp parallel for schedule(static)
    for (size_t x = 0; x < N; x++) A[x] = B[x] - z; }
  printf("M %d w %d: smallest covered share in [%.6f, %.6f], conjecture %.6f\n", M, w, lo, hi, 2. * M / (M * M + 1));
  vector<u32> col(N, 0); string best; double bm = 9;
  for (size_t s = 0; s < N; s++) if (!col[s]) { size_t x = s; char ch = 0; int k = 0; auto step = [&](size_t x) { float b = 1e9; size_t z = 0; mv(x, [&](size_t y, int q, char e) { if (A[y] + q < b) { b = A[y] + q; z = y; k = q; ch = e; } }); return z; };
    while (!col[x]) { col[x] = s + 1; x = step(x); }
    if (col[x] == s + 1) { string q; long m = 0; size_t y = x; do { y = step(y); q += ch; m += k; } while (y != x); double z = m / (double)q.size(); if (z < bm - 1e-12 || (z < bm + 1e-12 && q.size() < best.size())) bm = z, best = q; } }
  printf("PATTERN %d %zu %.6f %s\n", w, best.size(), bm, best.c_str());
}
