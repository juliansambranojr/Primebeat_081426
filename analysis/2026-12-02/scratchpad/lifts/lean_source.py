# The lean of the far terms (unit 0668: mean -0.024 of each term's own scale). Riemann-von Mangoldt:
# psi(y) = y - sum_rho y^rho/rho - log(2 pi) - (1/2) log(1 - y^-2). Test the constant: smooth part y - log(2 pi).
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
out = {}
for r in (10, 12):
    h = 2 ** (r / 2); res = {}
    for T in (15, 63, 127):
        if T * 2 ** r > MAXN: break
        pairs = [(t, k) for t in range(1, T + 1, 2) for k in range(1, t)]
        y = np.array([t * 2 ** r / k for t, k in pairs])
        e0 = np.array([psi[int(v)] for v in y]) - y
        e1 = e0 + C
        lam = (T + 1) // 2
        res[str(T)] = {"copies": lam,
                       "mean_own_scale_before": round(float((e0 / np.sqrt(y)).mean()), 4),
                       "mean_own_scale_after": round(float((e1 / np.sqrt(y)).mean()), 4),
                       "rms_own_scale_after": round(float(np.sqrt(((e1 / np.sqrt(y)) ** 2).mean())), 4),
                       "far_per_copy_before": round(float(e0.sum() / lam / h), 3),
                       "far_per_copy_after": round(float(e1.sum() / lam / h), 3),
                       "far_abs_per_copy_after": round(float(np.abs(e1).sum() / lam / h), 3)}
    out[str(r)] = res; print(r, json.dumps(res))
json.dump(out, open(sys.argv[1], "w"), indent=1)
