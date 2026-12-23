"""Whole-number certificate from bound2.py multipliers, same format as certify.py. certify2.py K (G = 2, 3) [S]
The smallest slack is computed here with integers cell by cell; check_cert.py (or check_cert.cpp) checks it again."""
import sys, json, gzip, numpy as np
K, G = int(sys.argv[1]), int(sys.argv[2]); SS = int(sys.argv[3]) if len(sys.argv) > 3 else 4000; sys.argv = ['x', str(K), str(G), '0']
exec(open(__file__.replace('certify2.py', 'bound2.py')).read().split("if __name__")[0])
S = SS; M = K * (K - 1) * S; mu = np.load(f'{here}/mu2_{K}_{G}.npy')
phi = np.rint(mu[:-2] * M).astype(np.int64).reshape(Q - 1, T); a, b = int(round(mu[-1] * S)), int(round(mu[-2] * S))
r = np.r_[phi.ravel() / M, b / S, a / S]; lo, hi, _ = price(r, iters=6000, tol=1.5e-6)
V = np.zeros(5**K); L.getV(P(V, ctypes.c_double)); pi = np.rint(V * M).astype(np.int64)
psi = np.rint(tensor(r[:-2].reshape(Q - 1, T), r[-1], r[-2]) * M).astype(np.int64)
okm = np.zeros((H, 5), np.int32); L.okm(P(okm, ctypes.c_int)); DN = [1, 2, 4, 3, 0, 0, 0, 0]; BIG = 1 << 50
A = [pi.copy() for _ in range(H)]
for c in range(K - 1, -1, -1):
    q = 5**c; n = 5**K // (5 * q); X = [x.reshape(n, 5, q) for x in A]; new = []
    for h in range(H):
        Y = np.full((n, 5, q), BIG)
        if c or h == L.start():
            for d in range(5):
                m = okm[h, d] | (192 if c == 0 and d < 3 else 0)
                for l in range(8):
                    if m >> l & 1: Y[:, d] = np.minimum(Y[:, d], X[nh[h, l]][:, DN[l]] + psi[c, h, l])
        new.append(Y.ravel())
    A = new
low = int((A[L.start()] - pi).min()); print(f'float {lo:.6f}  exact {low}/{M} = {low / M:.6f}')
tag = '' if S == 4000 else f'_S{S}'
json.dump(dict(K=K, G=G, S=S, bound=[low, M], a=a, b=b, phi=phi.tolist(), pi=pi.tolist()), gzip.open(f'{here}/cert_{K}_{G}{tag}.json.gz', 'wt'))
