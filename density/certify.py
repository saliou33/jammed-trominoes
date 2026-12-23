"""Turns the floating-point multipliers of bound.py into an all-integer certificate. certify.py K G"""
import ctypes, sys, os, json, gzip, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(here + '/libprice.so')
L.init.restype = ctypes.c_long; L.solve.restype = ctypes.c_double
K, G = int(sys.argv[1]), int(sys.argv[2]); mu = np.load(f'{here}/mu_{K}_{G}.npy'); S = 4000; M = K * (K - 1) * S
E = L.init(K); P = lambda a, t: a.ctypes.data_as(ctypes.POINTER(t))
w = np.arange(8**K); T = 8**G; Q = K - G + 1; tup = [(w >> (3 * p)) & (T - 1) for p in range(Q)]; lab = [(w >> (3 * c)) & 7 for c in range(K)]
phi = np.rint(mu[:(Q - 1) * T] * M).astype(np.int64).reshape(Q - 1, T); a = int(round(mu[-1] * S)); b = int(round(mu[-2] * S)) if len(mu) == (Q - 1) * T + 2 else 0
C = S * (K - 1) * sum((l >= 2).astype(np.int64) for l in lab) - a * (K - 1) * sum((l == 2).astype(np.int64) - (l == 5) for l in lab)
C -= b * ((K - 1) * sum((l == 1).astype(np.int64) for l in lab) - K * sum(((lab[c] <= 1) & (lab[c + 1] <= 1)).astype(np.int64) for c in range(K - 1)))
for p in range(1, Q): C += phi[p - 1][tup[0]] - phi[p - 1][tup[p]]
hi = ctypes.c_double(); buf = np.zeros(200000, np.uint32); ln = np.zeros(400, np.int32); nc = ctypes.c_int(); cf = (C / M).astype(np.float32)
lo = L.solve(P(cf, ctypes.c_float), 20000, ctypes.c_double(2e-6), ctypes.byref(hi), P(buf, ctypes.c_uint32), P(ln, ctypes.c_int), 400, 200000, ctypes.byref(nc))
V = np.zeros(5**K); L.getV(P(V, ctypes.c_double)); pi = np.rint(V * M).astype(np.int64)
off = np.zeros(5**K + 1, np.uint32); wd = np.zeros(E, np.uint32); nx = np.zeros(E, np.uint32); L.edges(P(off, ctypes.c_uint32), P(wd, ctypes.c_uint32), P(nx, ctypes.c_uint32))
src = np.repeat(np.arange(5**K), np.diff(off.astype(np.int64))); low = int((C[wd] + pi[nx] - pi[src]).min())
print(f'float {lo:.6f}  exact {low}/{M} = {low / M:.6f}   (6/11 = {6/11:.6f}, conjectured 0.6)')
json.dump(dict(K=K, G=G, S=S, bound=[low, M], a=a, b=b, phi=phi.tolist(), pi=pi.tolist()), gzip.open(f'{here}/cert_{K}_{G}.json.gz', 'wt'))
