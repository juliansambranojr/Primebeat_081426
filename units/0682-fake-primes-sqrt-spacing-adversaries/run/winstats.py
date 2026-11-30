# Per-row statistics of the forced prime counts P of the windows (spacing 2^floor(r/2)), from the .npz files of
# fake_win.py: the smooth placement's mean and least P, and for each drift the spread of (P_drift - P_smooth) and
# the drift's least P. Writes win_stats.json.
import json
import numpy as np
S = np.load("win_smooth0.0_k0_R20.npz"); out = {}
for tag in ["drift0.05", "drift0.1"]:
    D = np.load(f"win_{tag}_k0_R20.npz"); out[tag] = {}
    for r in sorted(D.files, key=int):
        if int(r) < 11: continue
        d = D[r] - S[r]
        out[tag][r] = {"windows": len(d), "P_mean_smooth": round(float(S[r].mean()), 2), "P_min_smooth": int(S[r].min()),
                       "dP_sd": round(float(d.std()), 2), "dP_min": int(d.min()), "dP_max": int(d.max()), "P_min": int(D[r].min())}
json.dump(out, open("win_stats.json", "w"), indent=1)
