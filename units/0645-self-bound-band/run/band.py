"""Chebyshev's identity split at row r's band. SelfBound.self_bound_resid (lean_stage3/Stage3/SelfBound.lean:97):
sum_{k<=N} (psi(N/k) - N/k) = log N! - N*H_N. At N = 2^R, row r = round(2R/3): the band is the k with N/k in
(2^(r-1), 2^r], which is k in [2^(R-r), 2^(R-r+1)), count c = 2^(R-r). F: k < 2^(R-r). P: k >= 2^(R-r+1), plus (1+gamma)N.
G = log N! - N*H_N + (1+gamma)N, prime-free. Each part over c*2^(r/2). The comparison was written before the run in
lean_stage3/design/table_side.md, candidate 11 (commit 779a9893). Exploratory: no prereg."""
import json, math
import numpy as np
from mpmath import mp, mpf, loggamma, harmonic, euler

mp.dps = 40
RMIN, RMAX = 12, 28
NMAX = 2 ** RMAX
sieve = np.ones(NMAX + 1, dtype=bool); sieve[:2] = False
for p in range(2, math.isqrt(NMAX) + 1):
    if sieve[p]: sieve[p * p::p] = False
primes = np.nonzero(sieve)[0]; del sieve
pts = [primes.astype(np.int64)]; wts = [np.log(primes.astype(np.float64))]
for p in primes[primes <= math.isqrt(NMAX)]:
    pk = int(p) * int(p); lp = math.log(int(p)); extra = []
    while pk <= NMAX: extra.append(pk); pk *= int(p)
    pts.append(np.array(extra, dtype=np.int64)); wts.append(np.full(len(extra), lp))
pp = np.concatenate(pts); w = np.concatenate(wts); o = np.argsort(pp, kind="stable"); pp = pp[o]; w = w[o]
cw = np.concatenate([[0.0], np.cumsum(w)])
def psi(q):  # q: int array
    return cw[np.searchsorted(pp, q, side="right")]

def part_sum(N, k0, k1):
    """sum over k in [k0, k1] of psi(N//k) (float) and of N/k (mpf), grouped by N//k."""
    s_psi = 0.0; k = k0
    while k <= k1:
        q = N // k; kend = min(k1, N // q)
        s_psi += float(psi(np.array([q]))[0]) * (kend - k + 1); k = kend + 1
    s_harm = N * (harmonic(k1) - harmonic(k0 - 1))
    return s_psi, s_harm

rows = []
for R in range(RMIN, RMAX + 1):
    N = 2 ** R; r = round(2 * R / 3); K1 = 2 ** (R - r); K2 = 2 ** (R - r + 1); c = K1
    unit = c * 2 ** (r / 2)
    Fp, Fh = part_sum(N, 1, K1 - 1)
    Bp, Bh = part_sum(N, K1, K2 - 1)
    Pp, Ph = part_sum(N, K2, N)
    F = mpf(Fp) - Fh; B = mpf(Bp) - Bh; P = mpf(Pp) - Ph + (1 + euler) * N
    G_free = loggamma(N + 1) - N * harmonic(N) + (1 + euler) * N
    G_prime = B + F + P
    logfact = loggamma(N + 1)
    own = (float(psi(np.array([2 ** r]))[0]) - 2 ** r) / 2 ** (r / 2)
    rows.append({"R": R, "r": r, "c": c,
                 "b": float(B / unit), "f": float(F / unit), "p": float(P / unit),
                 "g": float(G_free / unit), "G_free": float(G_free),
                 "check_rel": float(abs(G_prime - G_free) / logfact),
                 "band_mean_over_sqrt": float(B / c) / 2 ** (r / 2), "own_resid_over_sqrt": own})
xs = [x["R"] for x in rows]; ys = [abs(x["f"]) + abs(x["p"]) for x in rows]
mx = sum(xs) / len(xs); my = sum(ys) / len(ys)
slope = sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)
def corr(u, v):
    mu, mv = sum(u) / len(u), sum(v) / len(v)
    su = math.sqrt(sum((a - mu) ** 2 for a in u)); sv = math.sqrt(sum((a - mv) ** 2 for a in v))
    return sum((a - mu) * (b - mv) for a, b in zip(u, v)) / (su * sv)
b = [x["b"] for x in rows]; f = [x["f"] for x in rows]; p = [x["p"] for x in rows]
out = {"R_min": RMIN, "R_max": RMAX, "rows": rows,
       "read": {"check_rel_max": max(x["check_rel"] for x in rows), "check_rel_rule": 1e-9,
                "abs_f_max": max(abs(v) for v in f), "abs_p_max": max(abs(v) for v in p), "bound_rule": 2,
                "slope_abs_f_plus_abs_p": slope, "slope_rule": 0.05,
                "corr_b_f": corr(b, f), "corr_b_p": corr(b, p),
                "corr_b_minus_f_plus_p": corr(b, [-(u + v) for u, v in zip(f, p)]),
                "abs_g_max": max(abs(x["g"]) for x in rows)}}
json.dump(out, open("band.json", "w"), indent=1)
