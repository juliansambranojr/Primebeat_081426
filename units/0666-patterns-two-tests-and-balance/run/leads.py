# Two leads as every-row rules, against tables with the real rows' error size (sd 0.0217 * 2^(m/2)).
# Lead 1: share of small cells that are perfect powers. Lead 2: at cells near the balance line
# (wave and smooth within a factor 2), the share of the wave sum carried by the parents at even offsets k.
import sys, json, math
from math import comb
import numpy as np
from mpmath import mp, li, mpf
mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]; R = len(pi) - 1
real = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
S0 = [mpf(0), mpf(1)] + [li(mpf(2) ** m) - li(mpf(2) ** (m - 1)) for m in range(2, R + 1)]
Sf = [float(x) for x in S0]
s = 0.0217; rng = np.random.default_rng(3)
cells = [(r, d) for r in range(2, R + 1) for d in range(1, r)]
def is_pp(v):
    v = abs(v)
    if v < 4 or v.bit_length() > 48: return False
    for k in range(2, v.bit_length() + 1):
        a = round(v ** (1 / k))
        for b in (a - 1, a, a + 1):
            if b >= 2 and b ** k == v: return True
    return False
def cell(N, r, d): return sum((-1) ** k * comb(d, k) * N[r - k] for k in range(d + 1) if r - k >= 0)
def stats(N):
    W = [N[m] - Sf[m] for m in range(R + 1)]
    small = [c for c in cells if 4 <= abs(cell(N, *c)) < 2 ** 48]
    pp = sum(is_pp(cell(N, *c)) for c in small) / len(small)
    shares = []
    for r, d in cells:
        if d < 3 or r < 10: continue
        sm = cell(Sf, r, d)
        ev = sum(comb(d, k) * W[r - k] for k in range(0, d + 1, 2) if r - k >= 0)
        od = -sum(comb(d, k) * W[r - k] for k in range(1, d + 1, 2) if r - k >= 0)
        w = ev + od
        if sm != 0 and 0.5 <= abs(w / sm) <= 2 and (abs(ev) + abs(od)) > 0:
            shares.append(abs(ev) / (abs(ev) + abs(od)))
    return pp, (float(np.mean(shares)) if shares else float("nan")), len(shares)
def matched():
    return [0, 1] + [int(mp.nint(S0[m] + s * mpf(2) ** (m / 2) * rng.standard_normal())) for m in range(2, R + 1)]
rp, rs, rn = stats(real)
ctrl = [stats(matched()) for _ in range(200)]
pp = np.array([c[0] for c in ctrl]); sh = np.array([c[1] for c in ctrl])
out = {"real": {"pp_share": round(rp, 4), "even_share": round(rs, 4), "balance_cells": rn},
       "matched": {"pp_mean": round(float(pp.mean()), 4), "pp_sd": round(float(pp.std()), 4), "pp_share_below_real": round(float((pp < rp).mean()), 3),
                   "even_mean": round(float(np.nanmean(sh)), 4), "even_sd": round(float(np.nanstd(sh)), 4), "even_share_below_real": round(float((sh < rs).mean()), 3)}}
json.dump(out, open(sys.argv[2], "w"), indent=1); print(json.dumps(out, indent=1))
