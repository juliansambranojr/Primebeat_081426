"""O104 power study, synthetic data only (no zero read): base-2 edges q in (2, 3, 4, 6, 8, 12, 16, 24, 32) at depths
601..15000 through the deep engine, for 10 GUE height sets of 10000 (O101's generator, seed 7601), each against 200
shared-phase draws (seed 7602 + set). Reports the null's spread pooled over the 48 windows of 300 depths, the mean
correlation between windows, and the locked-rule rates on each set's own count and on it raised a third, two thirds
and four fifths. Output results/O104_power.json, guarded."""
import json, sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import O101_edge_correlation as O1
import O104_base2_deep as O
from utilities.resultsguard import guarded_write
t0 = time.time(); N = 10; KS = 10000; ND = 200; T = 0.05
QS = (2, 3, 4, 6, 8, 12, 16, 24, 32); D0, D1, WIN = 601, 15000, 300
r, d = O.edges(QS, D0, D1); wid = ((d - D0) // WIN).astype(int); NW = int(wid.max()) + 1
rng = np.random.default_rng(7601)
cases = {"as is": 1.0, "raised a third": 4 / 3, "raised two thirds": 5 / 3, "raised four fifths": 1.8}
res = {c: {"excess_real": 0, "consistent_with_chance": 0, "ambiguous": 0} for c in cases}; spread = []; wcorr = []; win_spread = []
for j in range(N):
    h = O1.heights_from_unfolded(O1.gue_unfolded(rng, KS)); ph = O.shared_phases(KS, ND, 7602 + j)
    obs, sig, nv = O.stream(h, r, d, ph)
    own = int((np.abs(obs) < T * sig).sum()); hit = np.abs(nv) < (T * sig)[:, None]
    null = hit.sum(0); Wn = np.array([hit[wid == w].sum(0) for w in range(NW)])
    cc = np.corrcoef(Wn); wcorr.append(float((np.nansum(cc) - NW) / (NW * NW - NW)))
    spread.append(float(null.std() / null.mean())); win_spread.append(float(np.median(Wn.std(1) / np.maximum(Wn.mean(1), 1e-9))))
    for c, f in cases.items(): res[c][O.rule(round(own * f), null)[0]] += 1
    print(j, own, round(float(null.mean()), 1), round(spread[-1], 3), round(wcorr[-1], 4), round(win_spread[-1], 3), round(time.time() - t0), flush=True)
out = {"schema_version": "1", "script": "O104_power.py", "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
       "params": {"sets": N, "heights": KS, "draws": ND, "edges": QS, "depths": [D0, D1], "window": WIN, "windows": NW, "seeds": [7601, "7602+j"]},
       "summary": {"rule_rates": {c: {k: v / N for k, v in r_.items()} for c, r_ in res.items()},
                   "pooled_sd_over_mean_median": round(float(np.median(spread)), 3), "window_sd_over_mean_median": round(float(np.median(win_spread)), 3),
                   "between_window_corr_median": round(float(np.median(wcorr)), 4)},
       "meta": {"wall_s": round(time.time() - t0, 1)}}
guarded_write(out, "results/O104_power.json"); print(json.dumps(out["summary"], indent=1))
