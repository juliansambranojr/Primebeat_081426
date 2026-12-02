# The wobble as the error of the truncation at its own band.
# Band M: heights 2 pi M^2 <= t < 2 pi (M+1)^2. The truncation there is the main sum of M terms,
#   Z_M(t) = 2 sum_{n<=M} n^(-1/2) cos(theta(t) - t log n),      Z(t) = Z_M(t) + R_M(t).
# For each band: the zeros of zeta (mpmath.zetazero), the real zeros of Z_M inside the band, their matching,
# and at every local extremum of Z_M in the band the margin |Z_M| / |R_M| with R_M = Z - Z_M (mpmath.siegelz).
# For rows N = 2^r: the zeros' term of the residual, T(N) = sum_gamma 2 Re Li(N^(1/2 + i gamma)), once with zeta's
# zeros and once with the truncations' zeros, each cut at the top of band MMAX. Their difference, over sqrt N, is the
# part of the wobble that the truncation's error carries up to that height.
import sys, json, math
import numpy as np
import mpmath as mp
from scipy.special import loggamma
MMAX = int(sys.argv[1]); mp.mp.dps = 20
def theta(t): return np.imag(loggamma(0.25 + 0.5j * t)) - 0.5 * t * math.log(math.pi)
CORR = len(sys.argv) > 2 and sys.argv[2] == "c0"   # add the first Riemann-Siegel term, a function of p = frac(sqrt(t / 2 pi))
def ZM(t, M):
    t = np.asarray(t, dtype=float); th = theta(t); s = np.zeros_like(t)
    for n in range(1, M + 1): s += 2 * n ** -0.5 * np.cos(th - t * math.log(n))
    if CORR:
        a = np.sqrt(t / (2 * math.pi)); p = a - M
        s = s + (-1) ** (M - 1) * a ** -0.5 * np.cos(2 * math.pi * (p * p - p - 1 / 16)) / np.cos(2 * math.pi * p)
    return s
def refine(f, a, b, it=60):
    fa = f(a)
    for _ in range(it):
        m = 0.5 * (a + b); fm = f(m)
        if (fa < 0) == (fm < 0): a, fa = m, fm
        else: b = m
    return 0.5 * (a + b)
top = 2 * math.pi * (MMAX + 1) ** 2
zeros = []; n = 1
while True:
    g = float(mp.im(mp.zetazero(n)))
    if g >= top: break
    zeros.append(g); n += 1
zeros = np.array(zeros)
out = {"MMAX": MMAX, "top": round(top, 3), "zeros_total": len(zeros), "bands": {}, "rows": {}}
trunc_all = []
for M in range(1, MMAX + 1):
    lo, hi = 2 * math.pi * M ** 2, 2 * math.pi * (M + 1) ** 2
    t = np.arange(lo, hi, 0.002); z = ZM(t, M)
    idx = np.nonzero(np.sign(z[:-1]) * np.sign(z[1:]) < 0)[0]
    tz = np.array([refine(lambda u: float(ZM(u, M)), t[i], t[i + 1]) for i in idx])
    true = zeros[(zeros >= lo) & (zeros < hi)]
    trunc_all.extend(tz.tolist())
    d = z[1:] - z[:-1]; ext = np.nonzero(np.sign(d[:-1]) * np.sign(d[1:]) < 0)[0] + 1
    margins = []
    for i in ext:
        zt = float(mp.siegelz(t[i])); r = zt - z[i]
        margins.append(abs(z[i]) / abs(r) if r != 0 else float("inf"))
    b = {"lo": round(lo, 2), "hi": round(hi, 2), "zeros_zeta": int(len(true)), "zeros_trunc": int(len(tz)), "extrema": int(len(ext)),
         "margin_min": round(float(min(margins)), 3) if margins else None, "margin_below_1": int(sum(1 for m in margins if m < 1))}
    if len(true) == len(tz) and len(true):
        dl = np.abs(tz - true)
        b.update(disp_max=round(float(dl.max()), 4), disp_mean=round(float(dl.mean()), 4), sum_disp_over_gamma=round(float((dl / true).sum()), 5))
    out["bands"][M] = b; print(M, json.dumps(b), flush=True)
trunc_all = np.array(trunc_all)
def term(N, gammas):
    L = math.log(N); s = mp.mpf(0)
    for g in gammas: s += 2 * mp.re(mp.ei(mp.mpc(0.5, g) * L))
    return float(s)
for r in range(12, 41, 4):
    N = 2 ** r; a = term(N, zeros); b2 = term(N, trunc_all)
    out["rows"][r] = {"zeta_over_sqrt": round(a / N ** 0.5, 4), "trunc_over_sqrt": round(b2 / N ** 0.5, 4), "diff_over_sqrt": round((b2 - a) / N ** 0.5, 4)}
    print(r, json.dumps(out["rows"][r]), flush=True)
json.dump(out, open(f"band_M{MMAX}{'_c0' if CORR else ''}.json", "w"), indent=1)
