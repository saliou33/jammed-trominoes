// helix: smallest share of covered cells in jammed straight-tromino packings of the plane that repeat under the
// shift (w,-1). Number the cells along one endless spiral: right neighbour i+1, lower neighbour i+w.
// Minimum mean cost by value iteration over 5^w states. Upper bounds for Goddard's mistiling ratio (1995).
// State digit d_i, i=0..w-1 = situation of the cell i ahead (0,1,2 empties above; 3 covered; 4 covered twice).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
using namespace std; typedef uint32_t u32; typedef uint8_t u8;
int main(int c, char **v) {
  int w = atoi(v[1]), it = c > 2 ? atoi(v[2]) : 2520; size_t N = 1; for (int i = 0; i < w; i++) N *= 5; size_t T = N / 5;
  // digit 0 lowest = next cell; after the step digits shift down and the processed cell becomes the top digit
  vector<u8> A(N, 0), B(N), S; long base = 0, sbase = 0; int from = it / 2;
  for (int t = 0; t < it; t++) {
    int mn = 255;
    #pragma omp parallel for reduction(min : mn) schedule(static)
    for (size_t x = 0; x < N; x++) {
      int d = x % 5; size_t r = x / 5; int b = 255; auto up = [&](size_t y, int k) { int q = A[y] + k; if (q < b) b = q; };
      if (d == 3) up(r, 0); else if (d == 4) up(r + 3 * T, 0);
      else {
        int p1 = x / T, p2 = x / (T / 5) % 5; // the two cells just before
        if (d < 2 && !((p1 == 1 || p1 == 2) && (p2 == 1 || p2 == 2))) up(r + (d + 1) * T, 0);
        up(r + 4 * T, 3);
        int e1 = r % 5, e2 = r / 5 % 5; if (e1 < 3 && e2 < 3) up(r - e1 + 3 - e2 * 5 + 15, 3);
      }
      B[x] = b; if (b < mn) mn = b;
    }
    #pragma omp parallel for schedule(static)
    for (size_t x = 0; x < N; x++) B[x] -= mn;
    base += mn; swap(A, B);
    if (t + 1 == from) { S = A; sbase = base; }
  }
  int lo = 1 << 30, hi = -lo; for (size_t x = 0; x < N; x++) { int d = A[x] - S[x]; lo = min(lo, d); hi = max(hi, d); }
  int P = it - from; printf("w %d: smallest covered share in [%.6f, %.6f]  (%ld..%ld per %d)\n", w, (base - sbase + lo) / (double)P, (base - sbase + hi) / (double)P, base - sbase + lo, base - sbase + hi, P);
  // follow the greedy policy to its cycles and print the best one as a word along the spiral:
  // . empty   H first cell of a horizontal piece   V top cell of a vertical piece   o other covered cell
  auto step = [&](size_t x, char &ch, int &k) { int d = x % 5; size_t r = x / 5; k = 0; if (d == 3) { ch = 'o'; return r; } if (d == 4) { ch = 'o'; return r + 3 * T; }
    int b = 1 << 20; size_t z = 0; auto up = [&](size_t y, int c, char q) { if (A[y] + c < b) { b = A[y] + c; z = y; ch = q; k = c; } };
    int p1 = x / T, p2 = x / (T / 5) % 5; if (d < 2 && !((p1 == 1 || p1 == 2) && (p2 == 1 || p2 == 2))) up(r + (d + 1) * T, 0, '.');
    up(r + 4 * T, 3, 'V'); int e1 = r % 5, e2 = r / 5 % 5; if (e1 < 3 && e2 < 3) up(r - e1 + 3 - e2 * 5 + 15, 3, 'H'); return z; };
  vector<u32> col(N, 0); string best; double bm = 9;
  for (size_t s = 0; s < N; s += 1 + N / 200000) if (!col[s]) { size_t x = s; char ch; int k; while (!col[x]) { col[x] = s + 1; x = step(x, ch, k); }
    if (col[x] == s + 1) { string q; int m = 0; size_t y = x; do { y = step(y, ch, k); q += ch; m += k; } while (y != x); double z = m / (double)q.size(); if (z < bm - 1e-12 || (z < bm + 1e-12 && q.size() < best.size())) bm = z, best = q; } }
  printf("PATTERN %d %zu %.6f %s\n", w, best.size(), bm, best.c_str());
}
