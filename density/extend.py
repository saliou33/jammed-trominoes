"""Start multipliers for a strip of K+1 columns from those of K columns (G = 2): average of the two placements.
extend.py mu_in.npy K -> mu2_{K+1}_2.npy"""
import sys, os, numpy as np
f, K = sys.argv[1], int(sys.argv[2]); here = os.path.dirname(os.path.abspath(__file__)); mu = np.load(f); Q = K - 1
assert len(mu) == (Q - 1) * 64 + 2; a, b = mu[-1], mu[-2]; phi = mu[:-2].reshape(Q - 1, 64)
t = np.arange(64); l1, l2 = t % 8, t // 8
u = lambda l: (l >= 2) * 1. - a * ((l == 2) * 1. - (l == 5)) - b * (l == 1)
def base(K):
    F = np.array([u(l1) / K + b * ((l1 < 2) & (l2 < 2)) / (K - 1) for _ in range(K - 1)]); F[-1] += u(l2) / K; return F
F = base(K); F[0] += phi.sum(0); F[1:] -= phi
N = np.zeros((Q + 1, 64)); N[:-1] += F / 2; N[1:] += F / 2
B = base(K + 1); g = 1 / K - 1 / (K + 1)
N[0] -= g * u(l2); N[1] += g * u(l1)   # changes nothing on real rows, makes the totals match
new = B - N; assert abs(new.sum(0)).max() < 1e-9, abs(new.sum(0)).max()
np.save(f'{here}/mu2_{K+1}_2.npy', np.r_[new[1:].ravel(), b, a])
