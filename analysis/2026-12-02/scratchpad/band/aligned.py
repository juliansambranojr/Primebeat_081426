# The count of a rule's points against the band's zeros, bands 1 to MMAX (at most 8).
# Rule A: the heights where the sine sum  I_M(t) = sum_{n<=M} n^(-1/2) sin(theta(t) - t log n)  is zero.
# Rule B: the extrema of zTrunc M (the truncation with its first rounding term).
# For rule A the script also reads zTrunc M at the points: does its sign change from each point to the next,
# and what is its least size.
import sys, json, math
import numpy as np
import mpmath as mp
from scipy.special import loggamma
MMAX = min(int(sys.argv[1]), 8)
def theta(t): return np.imag(loggamma(0.25 + 0.5j * t)) - 0.5 * t * math.log(math.pi)
def parts(t, M):
    t = np.asarray(t, dtype=float); th = theta(t); c = np.zeros_like(t); s = np.zeros_like(t)
    for n in range(1, M + 1):
        c += n ** -0.5 * np.cos(th - t * math.log(n)); s += n ** -0.5 * np.sin(th - t * math.log(n))
    a = np.sqrt(t / (2 * math.pi)); p = a - M
    r = (-1) ** (M + 1) * a ** -0.5 * np.cos(2 * math.pi * (p * p - p - 1 / 16)) / np.cos(2 * math.pi * p)
    return c, s, 2 * c + r
top = 2 * math.pi * (MMAX + 1) ** 2
zeros = []; n = 1
while True:
    g = float(mp.im(mp.zetazero(n)))
    if g >= top: break
    zeros.append(g); n += 1
zeros = np.array(zeros); out = {}
for M in range(1, MMAX + 1):
    lo, hi = 2 * math.pi * M ** 2, 2 * math.pi * (M + 1) ** 2
    t = np.arange(lo + 1e-6, hi, 0.0005); c, s, z = parts(t, M)
    ia = np.nonzero(np.sign(s[:-1]) * np.sign(s[1:]) < 0)[0]
    za = z[ia]                                            # zTrunc at the rule-A points (grid value just before the crossing)
    alt = int(np.sum(np.sign(za[:-1]) * np.sign(za[1:]) < 0))
    d = z[1:] - z[:-1]; ext = np.nonzero(np.sign(d[:-1]) * np.sign(d[1:]) < 0)[0] + 1
    nz = int(np.sum((zeros >= lo) & (zeros < hi)))
    out[M] = {"zeros_zeta": nz, "full_run_needs": nz + 1, "ruleA_points": int(len(ia)), "ruleA_sign_changes": alt,
              "ruleA_min_abs_zTrunc": round(float(np.abs(za).min()), 5), "ruleB_extrema": int(len(ext))}
    print(M, json.dumps(out[M]), flush=True)
json.dump(out, open(f"aligned_M{MMAX}.json", "w"), indent=1)
