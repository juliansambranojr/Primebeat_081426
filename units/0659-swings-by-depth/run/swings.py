"""The sign of the prime cell at each depth along the rows, and the sign of the smooth table's cell.
P(r,d) = tableFrom rowN r d, backward differences (lean_rh/Stage3/TablePort/Construction.lean:49),
row N(m) = pi(2^m) - pi(2^(m-1)); the smooth row L(m) = li(2^m) - li(2^(m-1)), m >= 2, so a smooth
cell is read only when its window's rows are all >= 2 (r >= d + 2). Rows to 36, as run in the session.
The first zero's factor per backward step, |1 - 2^(-rho1)| with rho1 = 1/2 + i*gamma1, and the turn
row it gives alone, from 2^(r-1-d) = 2 * 2^(r/2) * f^d / |rho1|. Exploratory: no prereg."""
import json
from math import comb, log2
from mpmath import li, mpf, mp, mpc, zetazero
mp.dps = 50

pi = [int(l) for l in open("pi_2pow.txt") if l.strip()]
R = 36
def N(m): return 0 if m <= 0 else pi[m] - pi[m - 1]
def L(m): return li(mpf(2) ** m) - li(mpf(2) ** (m - 1))
def cell(f, r, d): return sum((-1) ** k * comb(d, k) * f(r - k) for k in range(d + 1))
def sg(x): return "0" if x == 0 else ("+" if x > 0 else "-")

out = {"rows_to": R, "prime_signs": {}, "smooth_signs": {}, "last_negative_row": {}, "zeros": {},
       "smooth_negative_cells": 0, "smooth_cells": 0}
for d in [1, 3, 6, 8, 10, 12]:
    vals = {r: cell(N, r, d) for r in range(d + 1, R + 1)}
    out["prime_signs"][str(d)] = "".join(sg(vals[r]) for r in sorted(vals))
    neg = [r for r in vals if vals[r] < 0]
    out["last_negative_row"][str(d)] = max(neg) if neg else None
    out["zeros"][str(d)] = [r for r in sorted(vals) if vals[r] == 0]
    for r in out["zeros"][str(d)]:
        out.setdefault("zero_neighbours", {})[f"{r}_{d}"] = {"before": sg(cell(N, r - 1, d)), "after": sg(cell(N, r + 1, d)),
                                                              "after_last_negative": (max(neg) if neg else 0) < r}
for d in [6, 8, 10, 12]:
    s = "".join(sg(cell(L, r, d)) for r in range(d + 2, R + 1))
    out["smooth_signs"][str(d)] = s
    out["smooth_cells"] += len(s); out["smooth_negative_cells"] += s.count("-")
out["compare"] = {}
for r, d in [(20, 6), (30, 10), (36, 12)]:
    p, s = cell(N, r, d), float(cell(L, r, d))
    out["compare"][f"{r}_{d}"] = {"prime": p, "smooth": round(s, 3), "residual": round(p - s, 3)}
rho = zetazero(1)
g1 = float(rho.imag)
f = float(abs(1 - mpf(2) ** (-rho)))
out["gamma1"] = round(g1, 6)
out["omega1"] = round(g1 * float(mp.log(2)), 6)
out["omega1_mod_2pi"] = round(float((g1 * mp.log(2)) % (2 * mp.pi)), 6)
out["factor_gamma1"] = round(f, 4)
out["factor_worst"] = round(1 + 2 ** -0.5, 4)
out["factor_main"] = 0.5
out["turn_estimate_gamma1"] = {str(d): round(2 * ((1 + log2(f)) * d + 1 + log2(2 / float(abs(rho)))), 1)
                               for d in [6, 8, 10, 12]}
json.dump(out, open("swings.json", "w"), indent=1)
print(json.dumps(out))
