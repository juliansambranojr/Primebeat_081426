# The far terms' signed sum over the odd copies, predicted from the zeta zeros.
# e(y) = psi(y) - y + log(2 pi) ~ -sum_rho y^rho/rho. Far sum = sum_{t odd<=T} sum_{k<t} e(t 2^r / k)
#      = -sum_rho 2^(r rho) W_T(rho)/rho,  W_T(rho) = sum_t t^rho sum_{k<t} k^-rho.
# At a zero zeta(rho) = 0, so sum_{k<t} k^-rho ~ t^(1-rho)/(1-rho) - t^-rho/2, and W_T ~ lam^2/(1-rho) - lam/2.
# Per copy in units of 2^(r/2): far/lam/h ~ -lam * A(r) + B(r)/2,
#   A(r) = sum_rho 2^(i r gamma)/(rho(1-rho)),  B(r) = sum_rho 2^(i r gamma)/rho  (real parts, both signs of gamma).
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
C = math.log(2 * math.pi)
g = np.loadtxt(sys.argv[1]); rho = 0.5 + 1j * g
g2k = g[:2000]; rho2k = rho[:2000]
out = {}
for r in range(8, 18):
    h = 2 ** (r / 2); ph = np.exp(1j * r * math.log(2) * g)
    A = float(2 * np.real(ph / (rho * (1 - rho))).sum())
    B = float(2 * np.real(ph / rho).sum())
    row = (psi[2 ** r] - 2 ** r + C) / h
    res = {"A": round(A, 4), "B": round(B, 4), "row_residual_over_h": round(float(row), 4)}
    for T in (15, 63, 127):
        if T * 2 ** r > MAXN: break
        lam = (T + 1) // 2
        pairs = [(t, k) for t in range(1, T + 1, 2) for k in range(1, t)]
        y = np.array([t * 2 ** r / k for t, k in pairs])
        e = np.array([psi[int(v)] for v in y]) - y + C
        meas = float(e.sum() / lam / h)
        # exact W_T over the first 2000 zeros
        W = np.zeros(len(g2k), dtype=complex)
        for t in range(1, T + 1, 2):
            ks = np.arange(1, t)
            if len(ks): W += t ** rho2k * (ks[:, None] ** (-rho2k[None, :])).sum(0)
        exact2k = float(-2 * np.real(2 ** (r * rho2k) * W / rho2k).sum() / lam / h)
        approx = -lam * A + B / 2
        res[str(T)] = {"copies": lam, "measured": round(meas, 3), "zeros_exact_W_2000": round(exact2k, 3),
                       "approx_lamA_B": round(approx, 3)}
    out[str(r)] = res; print(r, json.dumps(res))
json.dump(out, open(sys.argv[2], "w"), indent=1)
