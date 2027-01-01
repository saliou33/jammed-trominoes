// exact W P 0 0 MAXSTATES_M, with ALLSEEDS=1 : does every jammed 1 x 3 packing that repeats under the shift (W right, P up) cover at least 24/41?
// The plane is folded to whole numbers, right = +P, down = +W, 0 < P < W without common factor. Weights 41 x (covered cells) - 24 per cell.
// It looks for a whole-number potential on all states that can occur (every starting border) and then tests every step. "violated edges 0" = proved.
// State, 4 bits per column j (next cell n+j): a = cell n+j-W empty, b = cell n+j-2W empty, c1 = cell n+j covered, c2 = cell n+j+W covered.
// Bits that can no longer matter are cleared. Search program: reach.cpp, same states.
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
  if (getenv("ALLSEEDS")) for (u64 m = 0; m < (1ull << (2 * W)); m++) { u64 z = 0; for (int j = 0; j < W; j++) z |= ((m >> (2 * j)) & 3) << (4 * j + 2); find(canon(z)); }
  for (size_t x = 0; x < st.size(); x++) { int k = moves(st[x], o, ch, cs); u32 e[3] = {NO, NO, NO}; for (int i = 0; i < k; i++) e[ch[i] == 'V' ? 1 : ch[i] == 'H' ? 2 : 0] = find(o[i]); ed.insert(ed.end(), e, e + 3);
    if (st.size() > cap) { printf("END w %d p %d: more than %.0f M states, given up\n", W, P, cap / 1e6); return 2; } }
  size_t N = st.size(); printf("w %d p %d: %zu states, %.0f s\n", W, P, N, omp_get_wtime() - t0); fflush(stdout); vector<u32>().swap(h);
  // states from which every way ends in a dead end are cut (repeat until nothing changes)
  vector<char> dead(N, 0); for (bool ch2 = true; ch2;) { ch2 = false; for (size_t x = N; x-- > 0;) if (!dead[x]) { bool live = false; for (int i = 0; i < 3; i++) { u32 &y = ed[3 * x + i]; if (y != NO && dead[y]) y = NO; if (y != NO) live = true; } if (!live) dead[x] = 1, ch2 = true; } }

  // exact: integer potentials D with D[x] <= D[y] + w(edge) for every live edge
  vector<int> D(N,0); int r=0; bool changed=true; long minD=0;
  for(;changed && r<20000;r++){ changed=false;
    #pragma omp parallel for reduction(||:changed) schedule(static)
    for(size_t x=0;x<N;x++) if(!dead[x]){ int b=D[x]; for(int i=0;i<3;i++){u32 y=ed[3*x+i]; if(y!=NO){ int d; 
      #pragma omp atomic read
      d=D[y];
      b=min(b,d+(i?3*41:0)-24);} } if(b<D[x]){
      #pragma omp atomic write
      D[x]=b;
      changed=true;} } }
  size_t bad=0,tight=0; for(size_t x=0;x<N;x++) if(!dead[x]){minD=min<long>(minD,D[x]); for(int i=0;i<3;i++){u32 y=ed[3*x+i]; if(y!=NO){int q=D[y]+(i?123:0)-24-D[x]; if(q<0)bad++; if(!q)tight++;}}}
  printf("EXACT w %d p %d seeds %s: states %zu, sweeps %d, violated edges %zu, min potential %ld -> %s, %.0f s\n",W,P,getenv("ALLSEEDS")?"all":"0",N,r,bad,minD,bad?"NOT PROVED":"every packing >= 24/41 exactly",omp_get_wtime()-t0); }
