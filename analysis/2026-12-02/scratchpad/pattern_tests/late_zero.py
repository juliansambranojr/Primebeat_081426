# Is a zero at row 20 a sign of primes, or of how small the rows' errors are?
# Control A: random-prime rows (Poisson spread, as pattern_tests.py). Control B: rows with the real rows'
# error size, mean li(2^m) - li(2^(m-1)) plus noise of sd s * 2^(m/2), s the real residuals' rms from row 10.
import sys, json
import numpy as np
from mpmath import mp, li, mpf
mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]; R = len(pi) - 1
real = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
mean = [0, 1] + [li(mpf(2) ** m) - li(mpf(2) ** (m - 1)) for m in range(2, R + 1)]
z = [float((real[m] - mean[m]) / mpf(2) ** (m / 2)) for m in range(10, R + 1)]
s = float(np.sqrt(np.mean(np.square(z))))
pois_sd = [float(mp.sqrt(mean[m]) / mpf(2) ** (m / 2)) for m in (10, 20, 40, 92)]
rng = np.random.default_rng(2)
def zeros(N):
    T = {(r, 0): N[r] for r in range(R + 1)}
    for d in range(1, R + 1):
        for r in range(R + 1):
            T[(r, d)] = T.get((r, d - 1), 0) - (T.get((r - 1, d - 1), 0) if r else 0)
    return [(r, d) for r in range(2, R + 1) for d in range(1, r) if T[(r, d)] == 0]
def poisson():
    return [0, 1] + [int(rng.poisson(float(mean[m]))) if mean[m] < 1e15 else int(mp.nint(mean[m] + mp.sqrt(mean[m]) * rng.standard_normal())) for m in range(2, R + 1)]
def matched():
    return [0, 1] + [int(mp.nint(mean[m] + s * mpf(2) ** (m / 2) * rng.standard_normal())) for m in range(2, R + 1)]
out = {"real_rms_over_h": round(s, 4), "poisson_sd_over_h": {k: round(v, 4) for k, v in zip(("10", "20", "40", "92"), pois_sd)}}
for name, f in (("poisson", poisson), ("matched", matched)):
    last = []; past20 = 0; nz = []
    for _ in range(500):
        zs = zeros(f()); nz.append(len(zs))
        last.append(max([r for r, d in zs] or [0])); past20 += sum(r > 20 for r, d in zs)
    last = np.array(last)
    out[name] = {"tables": 500, "mean_zeros": round(float(np.mean(nz)), 2), "share_last_zero_ge_20": round(float((last >= 20).mean()), 3),
                 "max_last_zero_row": int(last.max()), "zeros_past_row_20": int(past20), "median_last_zero_row": float(np.median(last))}
json.dump(out, open(sys.argv[2], "w"), indent=1); print(json.dumps(out, indent=1))
