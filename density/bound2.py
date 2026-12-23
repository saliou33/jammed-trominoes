"""Same bound as bound.py for wider strips (cell-by-cell pricing). bound2.py K G ITERS [SECONDS]
Multipliers are saved as phi (integers after rounding), a, b in the layout certify2.py expects."""
import ctypes, sys, time, os, numpy as np
from scipy.sparse import csc_matrix, hstack, vstack, identity
from scipy.optimize import linprog
here = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(here + '/libprice2.so'); L.solve.restype = ctypes.c_double
K, G, IT = map(int, sys.argv[1:4]); TL = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9
L.init(K, G); H = L.hist(); nh = np.zeros((H, 8), np.int32); P = lambda a, t: a.ctypes.data_as(ctypes.POINTER(t)); L.nexth(P(nh, ctypes.c_int))
T = 8**G; Q = K - G + 1; R = (Q - 1) * T + 2
hl = [(h if h < 8 else h - 8,) if G == 2 else (h // 8, h % 8) for h in range(H)] # labels remembered by a history, oldest first
emp = lambda l: l < 2
def tensor(phi, a, b):
    """phi[p-1][t]: multiplier of 'pattern t at place p' minus 'pattern t at place 0'."""
    psi = np.zeros((K, H, 8))
    for l in range(8): psi[:, :, l] += (l >= 2) / K - a * ((l == 2) * 1. - (l == 5)) / K - b * (l == 1) / K
    for h in range(H):
        for l in range(8):
            if emp(hl[h][-1]) and emp(l): psi[1:, h, l] += b / (K - 1)
            t = sum(x * 8**i for i, x in enumerate(hl[h] + (l,)))
            psi[G - 1, h, l] += phi[:, t].sum()
            for p in range(1, Q): psi[G - 1 + p, h, l] -= phi[p - 1, t]
    return psi
def column(c):
    lab = [(c >> (3 * i)) & 7 for i in range(K)]; v = np.zeros(R); n = len(c)
    tp = [sum(lab[p + i] * 8**i for i in range(G)) for p in range(Q)]; base = np.bincount(tp[0], minlength=T)
    for p in range(1, Q): v[(p - 1) * T:p * T] = (np.bincount(tp[p], minlength=T) - base) / n
    v[-1] = np.mean([(l == 2) * 1. - (l == 5) for l in lab])
    v[-2] = np.mean([l == 1 for l in lab]) - np.mean([(lab[i] < 2) & (lab[i + 1] < 2) for i in range(K - 1)])
    return v, np.mean([l >= 2 for l in lab])
def price(mu, iters=600, tol=2e-6):
    psi = tensor(mu[:-2].reshape(Q - 1, T), mu[-1], mu[-2]).astype(np.float32); hi = ctypes.c_double(); cyc = np.zeros(400000, np.uint32); ln = np.zeros(200, np.int32); nc = ctypes.c_int()
    lo = L.solve(P(psi, ctypes.c_float), iters, ctypes.c_double(tol), ctypes.byref(hi), P(cyc, ctypes.c_uint32), P(ln, ctypes.c_int), 200, 400000, ctypes.byref(nc)); out = []; q = 0
    for i in range(nc.value): out.append(cyc[q:q + ln[i]].astype(np.int64)); q += ln[i]
    return lo, hi.value, out
if __name__ == '__main__':
    cols, costs, seen, use = [], [], set(), []; t0 = time.time(); f = f'{here}/mu2_{K}_{G}.npy'
    cen = np.load(f) if os.path.exists(f) else np.zeros(R); box = 0.05
    def add(cs):
        n = 0
        for c in cs:
            key = tuple(np.sort(c))
            if key not in seen: seen.add(key); v, a = column(c); cols.append(csc_matrix(v.reshape(-1, 1))); costs.append(a); n += 1
        return n
    best, hi, cs = price(cen); add(cs); print('start bound %.6f' % best, flush=True); I = identity(R, format='csc')
    for it in range(IT):
        A = hstack(cols).tocsc(); n = A.shape[1]; cc = np.concatenate([costs, box + cen, box - cen]); one = csc_matrix(np.r_[np.ones(n), np.zeros(2 * R)].reshape(1, -1))
        r = linprog(cc, A_eq=vstack([hstack([A, I, -I]), one]).tocsc(), b_eq=np.r_[np.zeros(R), 1], bounds=(0, None), method='highs'); mu = r.eqlin.marginals[:R]
        lo, hi, cs = price(mu, tol=max(3e-6, min(1e-3, (r.fun - best) / 40))); k = add(cs); slack = r.x[n:].sum()
        if lo > best + 1e-7: best = lo; cen = mu.copy(); np.save(f, cen); box = min(box * 1.3, 1)
        else: box = max(box * 0.85, 4e-3)
        if it % 5 == 0 or k == 0: print('%3d master %.6f bound %.6f (gap %.1e) best %.6f cols %d new %d slack %.1e box %.2g  %.0fs' % (it, r.fun, lo, hi - lo, best, n, k, slack, box, time.time() - t0), flush=True)
        if k == 0 and slack < 1e-9 or time.time() - t0 > TL: break
        if k == 0: box = max(box * 3, 0.02)
    print('BEST', K, G, best)
