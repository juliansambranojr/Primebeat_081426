"""The prime table P and the composite table C of the dyadic rows, alone and as one object.
P(r,d) = tableFrom dyadicRow r d (lean/Construction.lean:49, lean/Zeros.lean:167); C = tableFrom compRow
(lean/DeepZeroBand.lean:53); T(r,d) = 2^(r-1-d), so P + C = T. Cells with d <= r-1 (every row used is >= 1).
Rows from pi_2pow.txt, pi(2^r) for r = 0..92. Exploratory: no prereg, no decision rule."""
import json
from math import sqrt
from mpmath import li, mpf

pi = [int(l) for l in open("pi_2pow.txt") if l.strip()]
R = len(pi) - 1
P = {(r, 0): pi[r] - pi[r - 1] for r in range(1, R + 1)}
for d in range(1, R):
    for r in range(d + 1, R + 1):
        P[r, d] = P[r, d - 1] - P[r - 1, d - 1]
T = {k: 2 ** (k[0] - 1 - k[1]) for k in P}
C = {k: T[k] - P[k] for k in P}
cells = sorted(P)
out = {"rows": R, "cells": len(cells), "params": {"rms_from_row": 60, "past_from_row": 40, "repeat_min": 50}}

out["P_zeros"] = [list(k) for k in cells if P[k] == 0]
out["C_zeros"] = [list(k) for k in cells if C[k] == 0]
out["C_20_6"] = C[20, 6]; out["T_20_6"] = T[20, 6]

# the band 0 <= P/T <= 1 and the first depth that leaves it
front = {}
for r in range(4, R + 1):
    for d in range(r):
        if not (0 <= P[r, d] <= T[r, d]):
            front[r] = d; break
out["frontier"] = {str(r): front[r] for r in sorted(front)}
out["frontier_over_r"] = {str(r): round(front[r] / r, 4) for r in (30, 50, 70, 92)}
out["zero_minus_frontier"] = {f"{r}_{d}": d - front[r] for (r, d) in [(4, 1), (8, 3), (20, 6)]}
near = [(r, d) for (r, d) in cells if d >= 1 and P[r, d] != 0 and abs(P[r, d]) / T[r, d] < 1e-3]
out["near_zero_share_below"] = 0.001
out["near_zeros"] = [{"r": r, "d": d, "share": round(P[r, d] / T[r, d], 6), "d_minus_frontier": d - front[r]} for (r, d) in near]

# inside the band and past it
out["share_row92"] = {str(d): round(P[92, d] / T[92, d], 4) for d in (0, 8, 16, 23)}
gr = [abs(P[92, d + 1] / P[92, d]) for d in range(front[92] + 2, 60)]
out["past_frontier_growth_row92_median"] = round(sorted(gr)[len(gr) // 2], 3)

# repeats of |value| >= 50 at two cells
from collections import defaultdict
pos = defaultdict(list)
for k in cells:
    if abs(P[k]) >= 50: pos[abs(P[k])].append(k)
out["repeats"] = [{"value": v, "cells": [list(k) for k in ks]} for v, ks in sorted(pos.items()) if len(ks) > 1]

# residual table E = table of (row - Li row), rms over rows 60..92 by depth
Li = {r: li(mpf(2) ** r) - li(mpf(2) ** (r - 1)) for r in range(2, R + 1)}
E = {(r, 0): P[r, 0] - Li[r] for r in range(2, R + 1)}
for d in range(1, 9):
    for r in range(d + 2, R + 1):
        E[r, d] = E[r, d - 1] - E[r - 1, d - 1]
rms = []
for d in range(9):
    xs = [float(E[r, d]) / 2 ** (r / 2) for r in range(60, R + 1)]
    rms.append(sqrt(sum(x * x for x in xs) / len(xs)))
out["resid_rms_over_sqrt"] = {str(d): round(rms[d], 4) for d in range(9)}
out["resid_rms_growth_d4_to_d8"] = round((rms[8] / rms[4]) ** 0.25, 3)

# edges and sums
edge = {r: P[r, r - 1] for r in range(1, R + 1)}
out["edge_growth_r92"] = round(abs(edge[92]) ** (1 / 92), 4)
out["edge_sign_changes_r2_92"] = sum(1 for r in range(2, R) if (edge[r] > 0) != (edge[r + 1] > 0))
out["row_sum_identity_holds"] = all(sum(P[r, d] + C[r, d] for d in range(r)) == 2 ** r - 1 for r in range(1, R + 1))
out["prime_power_depth_mod_p_holds"] = all(
    (P[r, q] - (P[r, 0] - P[r - q, 0])) % p == 0
    for p, q in [(2, 2), (2, 4), (2, 8), (3, 3), (3, 9), (5, 5)] for r in range(q + 1, R + 1))

# both tables as one object
out["P_eq_C_cells"] = [list(k) for k in cells if P[k] == C[k]]
out["balance_row92"] = {str(d): round(float(P[92, d] * C[92, d]) / (T[92, d] / 2) ** 2, 4) for d in (0, 12, 24, 28)}
past = [(r, d) for (r, d) in cells if r >= 40 and d >= front[r] + 3]
tp = sorted(abs(T[k] / P[k]) for k in past)
out["past_frontier3_T_over_P_median"] = float(f"{tp[len(tp) // 2]:.3g}")
past8 = [(r, d) for (r, d) in cells if r >= 40 and d >= front[r] + 8]
out["past_frontier8_T_over_P_max"] = round(float(max(abs(T[k] / P[k]) for k in past8)), 4)
out["C_negative_cells"] = sum(1 for k in cells if C[k] < 0)
out["P_negative_cells"] = sum(1 for k in cells if P[k] < 0)
json.dump(out, open("tables.json", "w"), indent=1)
