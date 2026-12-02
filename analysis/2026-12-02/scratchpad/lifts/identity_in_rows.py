# Chebyshev's identity in rows. sum_k psi(x/k) = log floor(x)!, so at N = t*2^r:
#   sum_k [psi(N/k) - psi(N/(2k))] = log N! - log (N/2)!     (every term a row: primes in (y/2, y])
# Row term D(y) = psi(y) - psi(y/2), smooth part y/2, no constant (log 2 pi cancels in the difference).
# Far terms: k < t (scales above 2^r). Zeros: e_D(y) ~ -sum_rho y^rho (1 - 2^-rho)/rho, so per copy
#   far/lam/h ~ -lam*A_D(r) + B_D(r)/2,  A_D = sum 2^(i r g)(1-2^-rho)/(rho(1-rho)),  B_D = sum 2^(i r g)(1-2^-rho)/rho.
import sys, json, math
import numpy as np
MAXN = 1 << 24
s = np.ones(MAXN + 1, dtype=bool); s[:2] = False
for i in range(2, int(MAXN ** 0.5) + 1):
    if s[i]: s[i*i::i] = False
lam_n = np.zeros(MAXN + 1)
for p in np.flatnonzero(s):
    q = int(p); lp = math.log(q)
    while q <= MAXN: lam_n[q] += lp; q *= p
psi = np.cumsum(lam_n)
g = np.loadtxt(sys.argv[1]); rho = 0.5 + 1j * g
rho2k = rho[:2000]
out = {}
for r in range(8, 18):
    h = 2 ** (r / 2); ph = np.exp(1j * r * math.log(2) * g); f = 1 - 2.0 ** (-rho)
    A = float(2 * np.real(ph * f / (rho * (1 - rho))).sum())
    B = float(2 * np.real(ph * f / rho).sum())
    row = (psi[2 ** r] - psi[2 ** (r - 1)] - 2 ** (r - 1)) / h
    res = {"A_D": round(A, 4), "B_D": round(B, 4), "row_residual_over_h": round(float(row), 4)}
    for T in (15, 63, 127):
        if T * 2 ** r > MAXN: break
        lam = (T + 1) // 2
        pairs = [(t, k) for t in range(1, T + 1, 2) for k in range(1, t)]
        y = np.array([t * 2 ** r / k for t, k in pairs])
        e = np.array([psi[int(v)] - psi[int(v / 2)] for v in y]) - y / 2
        W = np.zeros(len(rho2k), dtype=complex)
        for t in range(1, T + 1, 2):
            ks = np.arange(1, t)
            if len(ks): W += t ** rho2k * (ks[:, None] ** (-rho2k[None, :])).sum(0)
        f2k = 1 - 2.0 ** (-rho2k)
        exact2k = float(-2 * np.real(2 ** (r * rho2k) * f2k * W / rho2k).sum() / lam / h)
        res[str(T)] = {"copies": lam,
                       "mean_own_scale": round(float((e / np.sqrt(y)).mean()), 4),
                       "measured": round(float(e.sum() / lam / h), 3),
                       "zeros_exact_W_2000": round(exact2k, 3),
                       "approx_lamA_B": round(-lam * A + B / 2, 3),
                       "abs_per_copy": round(float(np.abs(e).sum() / lam / h), 3)}
    out[str(r)] = res; print(r, json.dumps(res))
json.dump(out, open(sys.argv[2], "w"), indent=1)
