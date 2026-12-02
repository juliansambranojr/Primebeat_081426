# The far scales of odd_lifts.py measured against their own rate: each error psi(y) - y over sqrt(y).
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
out = {}
for r in (10, 12):
    res = {}
    for T in (3, 15, 63, 127):
        z = [(psi[(t * 2 ** r) // k] - t * 2 ** r / k) / math.sqrt(t * 2 ** r / k) for t in range(1, T + 1, 2) for k in range(1, t)]
        z = np.array(z)
        res[str(T)] = {"terms": int(z.size), "mean": round(float(z.mean()), 3), "rms": round(float(np.sqrt((z ** 2).mean())), 3), "max_abs": round(float(np.abs(z).max()), 3)}
    out[str(r)] = res; print(r, res)
json.dump(out, open(sys.argv[1], "w"), indent=1)
