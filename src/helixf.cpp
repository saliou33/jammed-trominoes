// helixf W ITERS: like helix.cpp but with damped value iteration (V <- (V+TV)/2), whose greedy policy settles on an
// optimal cycle. Prints the best repeating pattern found; density/check_pattern.py checks it independently.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std; typedef uint32_t u32;
int main(int c, char **v) {
  int w = atoi(v[1]), it = atoi(v[2]); size_t N = 1; for (int i = 0; i < w; i++) N *= 5; const size_t T = N / 5; vector<float> A(N, 0), B(N);
  auto mv = [&](size_t x, auto up) { int d = x % 5; size_t r = x / 5; if (d == 3) { up(r, 0, 'o'); return; } if (d == 4) { up(r + 3 * T, 0, 'o'); return; }
    int p1 = x / T, p2 = x / (T / 5) % 5; if (d < 2 && !((p1 == 1 || p1 == 2) && (p2 == 1 || p2 == 2))) up(r + (d + 1) * T, 0, '.');
    up(r + 4 * T, 3, 'V'); int e1 = r % 5, e2 = r / 5 % 5; if (e1 < 3 && e2 < 3) up(r - e1 + 3 - e2 * 5 + 15, 3, 'H'); };
  float lo = 0, hi = 9;
  for (int t = 0; t < it && hi - lo > 2e-5; t++) { lo = 1e9; hi = -1e9;
    #pragma omp parallel for reduction(min : lo) reduction(max : hi) schedule(static)
    for (size_t x = 0; x < N; x++) { float b = 1e9; mv(x, [&](size_t y, int k, char) { b = min(b, A[y] + k); }); lo = min(lo, b - A[x]); hi = max(hi, b - A[x]); B[x] = 0.5f * (b + A[x]); }
    float z = B[0];
    #pragma omp parallel for schedule(static)
    for (size_t x = 0; x < N; x++) A[x] = B[x] - z; }
  printf("w %d: smallest covered share in [%.6f, %.6f]\n", w, lo, hi);
  vector<u32> col(N, 0); string best; double bm = 9; vector<pair<double, size_t>> found;
  for (size_t s = 0; s < N; s++) if (!col[s]) { size_t x = s; char ch = 0; int k = 0; auto step = [&](size_t x) { float b = 1e9; size_t z = 0; mv(x, [&](size_t y, int q, char e) { if (A[y] + q < b) { b = A[y] + q; z = y; k = q; ch = e; } }); return z; };
    while (!col[x]) { col[x] = s + 1; x = step(x); }
    if (col[x] == s + 1) { string q; int m = 0; size_t y = x; do { y = step(y); q += ch; m += k; } while (y != x); double z = m / (double)q.size(); if (z < bm - 1e-12 || (z < bm + 1e-12 && q.size() < best.size())) bm = z, best = q; } }
  printf("PATTERN %d %zu %.6f %s\n", w, best.size(), bm, best.c_str());
}
