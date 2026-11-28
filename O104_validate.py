"""O104 validation: the deep engine's closed form against the exact binomial engine (O103_edge_excess_multibase.terms)
on every base-2 edge cell q in (2, 3, 4, 6, 8, 12, 16, 24, 32), depths 17..1500, with the first 10000 zeros.
Reports, by depth band: the largest relative difference of a zero's term where the exact term exceeds 1e-12 of the
cell's scale; the largest difference of the cell's zeros' sum relative to its root-square size; and whether the
near-zero classification at t = 0.02, 0.05, 0.1 agrees cell by cell. Output results/O104_validation.json, guarded."""
import json, math, sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import O103_edge_excess_multibase as O3
import O104_base2_deep as O
from utilities.resultsguard import guarded_write
t0 = time.time()
QS = (2, 3, 4, 6, 8, 12, 16, 24, 32); D0, D1 = 17, 1500; K = 10000
h = np.loadtxt(O.ZEROS, max_rows=K)
r, d = O.edges(QS, D0, D1)
obs_c, sig_c, _ = O.stream(h, r, d)
bands = [(17, 100), (101, 300), (301, 600), (601, 1000), (1001, 1500)]
out = {"zeros": K, "cells": len(r), "bands": {}}
allagree = True
for b0, b1 in bands:
    sel = np.where((d >= b0) & (d <= b1))[0]
    rr = r[sel].astype(int); dd = d[sel].astype(int)
    RM = int(rr.max()); W = np.zeros((len(sel), RM + 1))
    for i, (ri, di) in enumerate(zip(rr, dd)):
        j = np.arange(di + 1)
        lw = np.array([math.lgamma(di + 1) - math.lgamma(k + 1) - math.lgamma(di - k + 1) for k in j]) + (ri - j) * O.L2 / 2 - (ri * O.L2 / 2 + di * O.LG)
        W[i, ri - j] = ((-1.0) ** j) * np.exp(lw)
    Cx, obs_x, sig_x = O3.terms(h, W, RM, O.L2)
    # termwise check on a sample of 200 zeros spread over the range
    zi = np.linspace(0, K - 1, 200).astype(int)
    Tc = O.closed_terms(h[zi], r[sel], d[sel]); Tx = Cx[:, zi].astype(np.complex128)
    big = np.abs(Tx) > 1e-12
    rel = float((np.abs(Tc - Tx)[big] / np.abs(Tx)[big]).max()) if big.any() else None
    sumdiff = float((np.abs(obs_c[sel] - obs_x) / sig_x).max())
    agree = {str(t): int(((np.abs(obs_c[sel]) < t * sig_c[sel]) != (np.abs(obs_x) < t * sig_x)).sum()) for t in (0.02, 0.05, 0.1)}
    allagree &= all(v == 0 for v in agree.values())
    out["bands"][f"{b0}_{b1}"] = {"cells": len(sel), "term_rel_diff_max": rel, "sum_diff_over_sigma_max": sumdiff,
                                  "classification_disagreements": agree, "near_zero_005_exact": int((np.abs(obs_x) < 0.05 * sig_x).sum())}
    print(b0, b1, out["bands"][f"{b0}_{b1}"], flush=True)
out["classification_identical_all_bands"] = bool(allagree)
out["meta"] = {"wall_s": round(time.time() - t0, 1)}
guarded_write(out, "results/O104_validation.json"); print(json.dumps(out, indent=1))
