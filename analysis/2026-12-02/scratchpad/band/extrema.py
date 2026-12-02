# The size of zTrunc M (the truncation with its first rounding term) at its own extrema, bands 1 to MMAX,
# against the bound (bandHi M)^(-3/4). No bare truncation is computed.
import sys, json, math
import numpy as np
from scipy.special import loggamma
MMAX = int(sys.argv[1])
def theta(t): return np.imag(loggamma(0.25 + 0.5j * t)) - 0.5 * t * math.log(math.pi)
def zT(t, M):
    t = np.asarray(t, dtype=float); th = theta(t); s = np.zeros_like(t)
    for n in range(1, M + 1): s += 2 * n ** -0.5 * np.cos(th - t * math.log(n))
    a = np.sqrt(t / (2 * math.pi)); p = a - M
    return s + (-1) ** (M + 1) * a ** -0.5 * np.cos(2 * math.pi * (p * p - p - 1 / 16)) / np.cos(2 * math.pi * p)
out = {}
for M in range(1, MMAX + 1):
    lo, hi = 2 * math.pi * M ** 2, 2 * math.pi * (M + 1) ** 2
    t = np.arange(lo + 1e-6, hi, 0.0005); z = zT(t, M)
    ok = np.abs(np.cos(2 * math.pi * (np.sqrt(t / (2 * math.pi)) - M))) > 1e-3     # away from the two points where c0 is 0/0
    d = z[1:] - z[:-1]; ext = np.nonzero((np.sign(d[:-1]) * np.sign(d[1:]) < 0) & ok[1:-1])[0] + 1
    vals = np.abs(z[ext]); i = int(np.argmin(vals))
    out[M] = {"extrema": int(len(ext)), "min_abs_at_extremum": round(float(vals[i]), 5), "at_t": round(float(t[ext][i]), 3),
              "bound": round(hi ** -0.75, 5), "ratio": round(float(vals[i]) / hi ** -0.75, 2)}
    print(M, json.dumps(out[M]), flush=True)
json.dump(out, open(f"extrema_M{MMAX}.json", "w"), indent=1)
