# The rule "the extrema of zTrunc M plus the two ends of band M", bands 1 to MMAX (at most 8).
# zTrunc M is the truncation with its first rounding term; no bare truncation is read.
# Per band: the points, the sign changes of zTrunc from each point to the next, the zeros of zeta, and the
# least size of zTrunc over the points, at the ends and at the extrema.
import sys, json, math
import numpy as np
import mpmath as mp
from scipy.special import loggamma
MMAX = min(int(sys.argv[1]), 8)
def theta(t): return np.imag(loggamma(0.25 + 0.5j * t)) - 0.5 * t * math.log(math.pi)
def zT(t, M):
    t = np.asarray(t, dtype=float); th = theta(t); s = np.zeros_like(t)
    for n in range(1, M + 1): s += 2 * n ** -0.5 * np.cos(th - t * math.log(n))
    a = np.sqrt(t / (2 * math.pi)); p = a - M
    return s + (-1) ** (M + 1) * a ** -0.5 * np.cos(2 * math.pi * (p * p - p - 1 / 16)) / np.cos(2 * math.pi * p)
top = 2 * math.pi * (MMAX + 1) ** 2
zeros = []; n = 1
while True:
    g = float(mp.im(mp.zetazero(n)))
    if g >= top: break
    zeros.append(g); n += 1
zeros = np.array(zeros); out = {}
for M in range(1, MMAX + 1):
    lo, hi = 2 * math.pi * M ** 2, 2 * math.pi * (M + 1) ** 2
    t = np.arange(lo + 1e-6, hi, 0.0005); z = zT(t, M)
    ok = np.abs(np.cos(2 * math.pi * (np.sqrt(t / (2 * math.pi)) - M))) > -1.0
    d = z[1:] - z[:-1]; ext = np.nonzero((np.sign(d[:-1]) * np.sign(d[1:]) < 0) & ok[1:-1])[0] + 1
    zlo, zhi = float(zT(np.array([lo]), M)[0]), float(zT(np.array([hi]), M)[0])
    vals = np.concatenate([[zlo], z[ext], [zhi]])
    changes = int(np.sum(np.sign(vals[:-1]) * np.sign(vals[1:]) < 0))
    nz = int(np.sum((zeros >= lo) & (zeros < hi)))
    out[M] = {"zeros_zeta": nz, "points": int(len(vals)), "sign_changes": changes, "full_run": bool(changes >= nz),
              "zTrunc_at_bandLo": round(zlo, 5), "zTrunc_at_bandHi": round(zhi, 5),
              "min_abs_at_extremum": round(float(np.abs(z[ext]).min()), 5),
              "closed_form_round_lo": round((-1) ** (M + 1) * M ** -0.5 * math.cos(math.pi / 8), 5)}
    print(M, json.dumps(out[M]), flush=True)
json.dump(out, open(f"ends_nomask_M{MMAX}.json", "w"), indent=1)
