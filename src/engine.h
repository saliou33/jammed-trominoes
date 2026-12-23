// Search engine shared by ijam.cpp (straight tromino) and vjam.cpp (L-tromino). The including file defines
// n, m, PC, moves(), need1(), need(), halfOK(), mirror(), paint(), bounds, setup().
static void beam(size_t W) {
  struct Nd { u64 s; int par; u16 g; u8 kind; u16 f; };
  // only the current layer keeps states; the history keeps parent*8+kind (4 bytes per node)
  vector<vector<u32>> H(n * m + 1); vector<Nd> cur, nx; cur.push_back({0, 0, 0, 0, 0});
  for (int t = 0; t < n * m; t++) {
    nx.clear();
    for (size_t i = 0; i < cur.size(); i++) moves(cur[i].s, t / m, t % m, [&](u64 s, int c, int k) {
      int j = (t + 1) % m, r = (t + 1) / m, fb = 0;   // fractional bound for ordering
      for (auto &v : bounds) fb = max(fb, need1(v, s, r, j));
      if (fb < 1000000) nx.push_back({s, (int)i, (u16)(cur[i].g + c), (u8)k, (u16)(fb + PC * (cur[i].g + c))}); });
    sort(nx.begin(), nx.end(), [](const Nd &a, const Nd &b) { return a.s != b.s ? a.s < b.s : a.g < b.g; });
    nx.erase(unique(nx.begin(), nx.end(), [](const Nd &a, const Nd &b) { return a.s == b.s; }), nx.end());
    if (nx.size() > W) { nth_element(nx.begin(), nx.begin() + W, nx.end(), [](const Nd &a, const Nd &b) { return a.f < b.f; }); nx.resize(W); }
    H[t + 1].resize(nx.size()); for (size_t i = 0; i < nx.size(); i++) H[t + 1][i] = (u32)nx[i].par * 8 + nx[i].kind;
    swap(cur, nx);
  }
  int bi = -1; for (size_t i = 0; i < cur.size(); i++) if (bi < 0 || cur[i].g < cur[bi].g) bi = i;
  if (bi < 0) { puts("beam: nothing"); return; }
  printf("BEAM %d %d pieces %d\n", n, m, cur[bi].g);
  vector<string> g(n, string(m, '.')); int id = 0;
  for (int t = n * m; t > 0; t--) { u32 x = H[t][bi]; int r = (t - 1) / m, c = (t - 1) % m, kind = x & 7; char ch = 'A' + id % 26; if ((id / 26) & 1) ch += 32;
    if (kind) { paint(g, kind, r, c, ch); id++; } bi = x >> 3; }
  for (auto &x : g) puts(x.c_str());
}
static inline u64 hsh(u64 x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ull; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; return x ^ (x >> 32); }
// Exact search. Layers of states are kept on disk in DIR (work queue, deepest first), so memory stays bounded
// and a stopped run continues where it was. Entry: state in the low 54 bits, pieces used in bits 54..62.
static const u64 EMPTY = ~0ull, SM = (1ull << 54) - 1;
static size_t cap; static u64 *A, *B;
// one row, from the entries of `in`; result in table A (size *ca, *cnt entries). false = table overflow
static bool doRow(const vector<u64> &in, int r, int T, size_t &ca, size_t &cnt, double &total, size_t &peak) {
  ca = 1024; while (ca < in.size() * 2 && ca < cap) ca *= 2;
  if (in.size() > ca * 0.9) return false;
  #pragma omp parallel for schedule(static)
  for (size_t i = 0; i < ca; i++) A[i] = i < in.size() ? in[i] : EMPTY; // plain list, read once
  cnt = in.size();
  for (int j = 0; j < m; j++) {
    int t = r * m + j; size_t cb = 1024; while ((cb < cnt * 2 || (cb < (1u << 22) && cb < cnt * 4)) && cb < cap) cb *= 2;
    size_t nw; bool over;
    for (;;) {
      nw = 0; over = false; atomic<size_t> glob(0);
      #pragma omp parallel for schedule(static)
      for (size_t i = 0; i < cb; i++) B[i] = EMPTY;
      #pragma omp parallel reduction(+ : nw)
      { size_t loc = 0; const int Q = 32; u64 buf[Q]; int nb = 0;
        auto flush = [&]() { for (int q = 0; q < nb; q++) { u64 e = buf[q], s = e & SM; size_t h = hsh(s) & (cb - 1);
            for (;;) { u64 o = __atomic_load_n(&B[h], __ATOMIC_RELAXED);
              if (o == EMPTY) { if (__atomic_compare_exchange_n(&B[h], &o, e, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { loc++; break; } }
              if ((o & SM) == s) { while ((e >> 54) < (o >> 54) && !__atomic_compare_exchange_n(&B[h], &o, e, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)); break; }
              h = (h + 1) & (cb - 1); } } nb = 0; };
        #pragma omp for schedule(dynamic, 16384)
        for (size_t i = 0; i < ca; i++) { if (A[i] == EMPTY || __atomic_load_n(&over, __ATOMIC_RELAXED)) continue;
          u64 s = A[i] & SM; int g = A[i] >> 54;
          moves(s, r, j, [&](u64 y, int c, int) { int g2 = g + c; int room = T - g2; if (room < 0) return;
            if (need(y, t + 1, room + 1) > room) return;
            if (!halfOK(y, t + 1, g2, T)) return;
            if (j == m - 1) y = min(y, mirror(y)); // left-right symmetry between rows
            buf[nb] = y | (u64)g2 << 54; __builtin_prefetch(&B[hsh(y) & (cb - 1)], 1); if (++nb == Q) flush(); });
          if (loc >= 1000) { size_t tot = glob.fetch_add(loc) + loc; nw += loc; loc = 0; if (tot > cb * 0.85) __atomic_store_n(&over, true, __ATOMIC_RELAXED); }
        }
        flush(); nw += loc; }
      if (over || nw > cb * 0.9) { if (cb >= cap) return false; cb *= 2; continue; }
      break;
    }
    swap(A, B); ca = cb; cnt = nw; total += nw; if (cnt > peak) peak = cnt;
    if (!cnt) break;
  }
  return true;
}
static void save(const string &dir, int row, int id, const u64 *p, size_t k) {
  char nm[64]; snprintf(nm, 64, "/r%02d_%06d", row, id); string f = dir + nm;
  FILE *o = fopen((f + ".tmp").c_str(), "wb"); if (!o || fwrite(p, 8, k, o) != k || fclose(o)) { puts("write error"); exit(3); }
  rename((f + ".tmp").c_str(), (f + ".bin").c_str());
}
static void prove(int T, int lg, string dir) {
  cap = 1ull << lg; A = (u64 *)aligned_alloc(1 << 21, cap * 8); B = (u64 *)aligned_alloc(1 << 21, cap * 8);
  if (!A || !B) { puts("no memory"); exit(3); }
  size_t LIM = cap / 6, peak = 0; double t0 = omp_get_wtime(), total = 0; int id = 0, best = 999, jobs = 0;
  if (!filesystem::exists(dir)) { filesystem::create_directories(dir); u64 z = 0; save(dir, 0, 0, &z, 1); }
  else { ifstream f(dir + "/status"); f >> id >> best >> total >> peak >> jobs; printf("resume: id %d best %d jobs %d\n", id, best, jobs); }
  for (;;) {
    string pick; int left = 0; // deepest layer first: keeps the queue small
    for (auto &e : filesystem::directory_iterator(dir)) { string q = e.path().filename(); if (q.size() > 4 && q.substr(q.size() - 4) == ".bin") { left++; pick = max(pick, q); } }
    if (pick.empty()) break;
    int row = atoi(pick.substr(1, 2).c_str()); vector<u64> cur(filesystem::file_size(dir + "/" + pick) / 8);
    { FILE *f = fopen((dir + "/" + pick).c_str(), "rb"); if (fread(cur.data(), 8, cur.size(), f) != cur.size()) { puts("read error"); exit(3); } fclose(f); }
    size_t in0 = cur.size(); int row0 = row; string tr;
    while (row < n && cur.size()) {
      size_t ca, cnt; bool ok = doRow(cur, row, T, ca, cnt, total, peak);
      if (!ok) { // split the input in two and queue the parts
        if (cur.size() < 2) { puts("OVERFLOW"); exit(2); }
        size_t h = cur.size() / 2; save(dir, row, ++id, cur.data(), h); save(dir, row, ++id, cur.data() + h, cur.size() - h); cur.clear(); tr += " split"; break; }
      vector<u64>().swap(cur); cur.reserve(cnt); for (size_t i = 0; i < ca; i++) if (A[i] != EMPTY) cur.push_back(A[i]);
      if (cur.size() != cnt) { puts("count mismatch"); exit(4); }
      row++; char b[40]; snprintf(b, 40, " %d:%zu", row, cnt); tr += b;
      if (row < n && cur.size() > LIM) {
        __gnu_parallel::sort(cur.begin(), cur.end(), [](u64 a, u64 b) { return (a & SM) < (b & SM); }, __gnu_parallel::balanced_quicksort_tag());
        size_t parts = cur.size() / LIM + 1, st = 0;
        for (size_t p = 1; p <= parts; p++) { size_t en = cur.size() * p / parts; save(dir, row, ++id, cur.data() + st, en - st); st = en; }
        cur.clear(); tr += " queued"; break; }
    }
    if (row == n) for (u64 e : cur) best = min(best, (int)(e >> 54));
    jobs++;
    { ofstream f(dir + "/status.tmp"); f << id << ' ' << best << ' ' << total << ' ' << peak << ' ' << jobs << '\n'; }
    filesystem::rename(dir + "/status.tmp", dir + "/status"); filesystem::remove(dir + "/" + pick);
    printf("job %d row %d in %zu |%s | left %d best %d %.0fs\n", jobs, row0, in0, tr.c_str(), left - 1, best, omp_get_wtime() - t0); fflush(stdout);
  }
  if (best == 999) printf("NONE %d %d: no jammed layout with <= %d pieces (peak %zu, total %.3g, %.0fs)\n", n, m, T, peak, total, omp_get_wtime() - t0);
  else printf("MIN %d %d = %d (peak %zu, total %.3g, %.0fs)\n", n, m, best, peak, total, omp_get_wtime() - t0);
}
int main(int c, char **v) {
  if (c < 5 || (!strcmp(v[1], "prove") && c < 7)) { puts(PROG " beam n m WIDTH | " PROG " prove n m T LOG2CAP DIR"); return 1; }
  n = atoi(v[2]); m = atoi(v[3]); useHalf = !strcmp(v[1], "prove"); setup();
  for (auto &b : bounds) { printf("root bound %.3f (cuts", rootOf(b)); for (auto &p : b) if (p.a) printf(" %d", p.a); puts(")"); }
  if (!strcmp(v[1], "root")) return 0;
  fflush(stdout);
  if (!strcmp(v[1], "beam")) beam(atoll(v[4])); else prove(atoi(v[4]), atoi(v[5]), v[6]);
}
