# EXPLORATORY design check for a base-2-only edge test on unseen depths. Synthetic GUE heights only (no true zero read).
# Base-2 edges row = depth + q, q in (1,2,3,4,6,8,12,16,24,32), depths 601..1500 (never counted on the true zeros).
# Null: one random phase per zero shared by all cells. Reports the null's spread, the correlation between the
# depth windows 601-900, 901-1200, 1201-1500, and the rule's power at planted excesses.
import sys, json, math, numpy as np
sys.path.insert(0, '/home/user/Primebeat_081426')
import O101_edge_correlation as O1, O103_edge_excess_multibase as O3
QS = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32); D0, D1 = 601, 1500
def geometry():
    lb = math.log(2); lg = math.log(1 + 2 ** -0.5)
    cells = [(d + q, d) for q in QS for d in range(D0, D1 + 1)]
    RMAX = max(r for r, d in cells); W = np.zeros((len(cells), RMAX + 1))
    for i, (r, d) in enumerate(cells):
        j = np.arange(d + 1)
        lw = np.array([math.lgamma(d + 1) - math.lgamma(k + 1) - math.lgamma(d - k + 1) for k in j]) + (r - j) * lb / 2 - (r * lb / 2 + d * lg)
        W[i, r - j] = ((-1.0) ** j) * np.exp(lw)
    return cells, W, RMAX, lb
cells, W, R, lb = geometry(); dd = np.array([d for r, d in cells])
win = [(dd >= a) & (dd <= b) for a, b in ((601, 900), (901, 1200), (1201, 1500))]
rng = np.random.default_rng(7501); N = 12; ND = 200
cases = {"as is": 1.0, "raised a third": 4 / 3, "raised two thirds": 5 / 3, "raised four fifths": 1.8}
res = {c: {"excess_real": 0, "consistent_with_chance": 0, "ambiguous": 0} for c in cases}; spread = []; wcorr = []
for j in range(N):
    h = O1.heights_from_unfolded(O1.gue_unfolded(rng, 10000))
    C, obs, sig = O3.terms(h, W, R, lb)
    own = int((np.abs(obs) < 0.05 * sig).sum())
    ph = np.concatenate(O3.phases(len(h), ND, 7502 + j), 1)
    V = np.abs((C @ ph).real) < 0.05 * sig[:, None]
    null = V.sum(0); spread.append(float(null.std() / null.mean()))
    Wn = np.array([V[w].sum(0) for w in win]); c = np.corrcoef(Wn); wcorr.append(float((c.sum() - 3) / 6))
    for k, f in cases.items(): res[k][O3.rule(round(own * f), null)[0]] += 1
    print(j, own, round(float(null.mean()), 1), round(spread[-1], 3), round(wcorr[-1], 3), flush=True)
out = {"cells": len(cells), "sets": N, "draws": ND, "sd_over_mean_median": round(float(np.median(spread)), 3),
       "window_corr_median": round(float(np.median(wcorr)), 3), "rule_rates": {k: {a: b / N for a, b in v.items()} for k, v in res.items()}}
json.dump(out, open('/home/user/Primebeat_081426/analysis/2026-11-28/o104_base2_deep/deep_design_output.json', 'w'), indent=1); print(json.dumps(out, indent=1))
