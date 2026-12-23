"""Lower bound on the covered share of any jammed straight-tromino packing of the plane, by column generation.
bound.py K G ITERS : strip of K columns, features = label patterns on G consecutive columns."""
import ctypes, sys, time, numpy as np, os, highspy
from scipy.sparse import csc_matrix
from scipy.optimize import linprog
here = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(here + '/libprice.so')
L.init.restype = ctypes.c_long; L.solve.restype = ctypes.c_double
K, G, IT = map(int, sys.argv[1:4])
E = L.init(K); print('states', 5**K, 'edges', E, flush=True)
P = lambda a, t: a.ctypes.data_as(ctypes.POINTER(t))
NW = 8**K; words = np.arange(NW, dtype=np.int64); T = 8**G; Q = K - G + 1
tup = [((words >> (3 * p)) & (T - 1)) for p in range(Q)]
lab = lambda c: (words >> (3 * c)) & 7
cov = np.mean([(lab(c) >= 2) for c in range(K)], axis=0).astype(np.float64)
# symmetry: turning by 90 degrees swaps vertical and horizontal pieces, so both have the same frequency
# ... and two adjacent empty cells are as often side by side as one above the other
hv = np.mean([(lab(c) == 2).astype(float) - (lab(c) == 5) for c in range(K)], axis=0)
ee = np.mean([(lab(c) == 1).astype(float) for c in range(K)], axis=0) - np.mean([((lab(c) <= 1) & (lab(c + 1) <= 1)).astype(float) for c in range(K - 1)], axis=0)
R = (Q - 1) * T + 2
def column(cyc):
    v = np.zeros(R)
    n = len(cyc); base = np.bincount(tup[0][cyc], minlength=T)
    for p in range(1, Q): v[(p - 1) * T:p * T] = (np.bincount(tup[p][cyc], minlength=T) - base) / n
    v[-1] = hv[cyc].mean(); v[-2] = ee[cyc].mean(); return v, cov[cyc].mean()
cols, costs, seen = [], [], set()
mu = np.zeros(R); best = -1; bestmu = mu; t0 = time.time(); cen = mu.copy()
def price(mu, iters=400, tol=1e-7):
    c = cov - mu[-1] * hv - mu[-2] * ee
    for p in range(1, Q): m = mu[(p - 1) * T:p * T]; c = c - m[tup[p]] + m[tup[0]]
    c = c.astype(np.float32); hi = ctypes.c_double(); cyc = np.zeros(200000, np.uint32); ln = np.zeros(400, np.int32); nc = ctypes.c_int()
    lo = L.solve(P(c, ctypes.c_float), iters, ctypes.c_double(tol), ctypes.byref(hi), P(cyc, ctypes.c_uint32), P(ln, ctypes.c_int), 400, 200000, ctypes.byref(nc))
    out = []; q = 0
    for i in range(nc.value): out.append(cyc[q:q + ln[i]].astype(np.int64)); q += ln[i]
    return lo, hi.value, out
def add(cs):
    n = 0
    for c in cs:
        key = tuple(np.sort(c))
        if key in seen: continue
        seen.add(key); v, a = column(c); cols.append(csc_matrix(v.reshape(-1, 1))); costs.append(a); n += 1
    return n
from scipy.sparse import hstack, identity
box = 0.5
lo, hi, cs = price(mu); add(cs); print('plain strip bound %.5f' % lo, flush=True); best = lo
for it in range(IT):
    A = hstack(cols).tocsc(); n = A.shape[1]
    # stabilised master: |mu - cen| <= box, i.e. slack columns priced at box
    I = identity(R, format='csc'); Aeq = hstack([A, I, -I]).tocsc(); cc = np.concatenate([costs, box + cen, box - cen])
    one = csc_matrix(np.concatenate([np.ones(n), np.zeros(2 * R)]).reshape(1, -1))
    from scipy.sparse import vstack
    r = linprog(cc, A_eq=vstack([Aeq, one]).tocsc(), b_eq=np.concatenate([np.zeros(R), [1]]), bounds=(0, None), method='highs')
    y = r.eqlin.marginals; mu = y[:R]; ub = r.fun
    lo, hi, cs = price(mu); k = add(cs)
    if lo > best + 1e-9: best = lo; cen = mu.copy(); bestmu = mu.copy(); np.save(here + '/mu_%d_%d.npy' % (K, G), bestmu); box = min(box * 1.5, 5)
    else: box = max(box * 0.6, 1e-3)
    if it % 5 == 0 or k == 0: print('%3d master %.6f bound %.6f best %.6f cols %d new %d box %.3g  %.0fs' % (it, ub, lo, best, n, k, box, time.time() - t0), flush=True)
    slack = r.x[n:].sum()
    if k == 0 and slack < 1e-9: break
    if k == 0 or slack > 1e-9: box = max(box, 0.02)
print('BEST', K, G, best)
