# How Pascal combines the rows at (20,6), where the waves meet the smooth part, and the landing count.
import sys, json, math
from math import comb
from mpmath import mp, li, mpf
mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]; R = len(pi) - 1
N = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
S0 = [mpf(0), mpf(1)] + [li(mpf(2) ** m) - li(mpf(2) ** (m - 1)) for m in range(2, R + 1)]
W0 = [mpf(N[m]) - S0[m] for m in range(R + 1)]
def st(f, r, d): return sum((-1) ** k * comb(d, k) * f[r - k] for k in range(d + 1) if r - k >= 0)
out = {}
# 1. the seven parents of (20,6): each row's smooth part and wave, with its Pascal weight
par = []
for k in range(7):
    m = 20 - k; w = (-1) ** k * comb(6, k)
    par.append({"row": m, "weight": w, "count": N[m], "wave": round(float(W0[m]), 1),
                "weighted_smooth": round(float(w * S0[m]), 1), "weighted_wave": round(float(w * W0[m]), 1)})
out["parents_20_6"] = par
out["cell_20_6"] = {"smooth": round(float(st(S0, 20, 6)), 2), "wave": round(float(st(W0, 20, 6)), 2), "cell": st(N, 20, 6)}
out["wave_sign_by_row_14_20"] = ["+" if W0[m] > 0 else "-" for m in range(14, 21)]
# 2. where the waves meet the smooth part: at each depth, the first row from which |smooth| > |wave| for good
cells = [(r, d) for r in range(2, R + 1) for d in range(1, r)]
S = {c: st(S0, *c) for c in cells}; W = {c: st(W0, *c) for c in cells}
line = {}
for d in range(1, 26):
    rs = [r for r in range(d + 1, R + 1)]
    bad = [r for r in rs if abs(W[(r, d)]) >= abs(S[(r, d)])]
    line[d] = (max(bad) + 1) if bad else d + 1
out["smooth_wins_from_row"] = line
fit = [(d, line[d]) for d in range(4, 26) if line[d] <= R]
sx = sum(d for d, _ in fit); sy = sum(r for _, r in fit); sxx = sum(d * d for d, _ in fit); sxy = sum(d * r for d, r in fit); n = len(fit)
b = (n * sxy - sx * sy) / (n * sxx - sx * sx); a = (sy - b * sx) / n
out["line_fit"] = {"slope": round(b, 3), "intercept": round(a, 2), "depths": [fit[0][0], fit[-1][0]]}
out["predicted_slope"] = round(1 / (0.5 / math.log2(2 * (1 + 2 ** -0.5))), 3)
# 3. landing: chance a cell is exactly 0, from its smooth part and the wave size nearby at its depth
def sigma(r, d):
    vs = [float(W[(q, d)]) ** 2 for q in range(max(d + 1, r - 3), min(R, r + 3) + 1)]
    return math.sqrt(sum(vs) / len(vs))
def p0(r, d):
    s = sigma(r, d); m = float(S[(r, d)])
    if s < 0.5: return 1.0 if abs(m) < 0.5 else 0.0
    return min(1.0, math.exp(-m * m / (2 * s * s)) / (s * math.sqrt(2 * math.pi)))
E = {"rows_2_10": 0.0, "rows_11_20": 0.0, "rows_21_40": 0.0, "rows_41_92": 0.0}
for r, d in cells:
    if r <= 3: continue
    k = "rows_2_10" if r <= 10 else "rows_11_20" if r <= 20 else "rows_21_40" if r <= 40 else "rows_41_92"
    E[k] += p0(r, d)
out["expected_zeros"] = {k: round(v, 3) for k, v in E.items()}
out["observed_zeros"] = {"rows_2_10": 3, "rows_11_20": 1, "rows_21_40": 0, "rows_41_92": 0}
json.dump(out, open(sys.argv[2], "w"), indent=1, default=str); print(json.dumps(out, indent=1, default=str))
