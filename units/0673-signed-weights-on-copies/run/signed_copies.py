# Chebyshev's move on the copies. In rows, the far terms of copy t carry the forward wave as t/(1-rho) for every zero
# (unit 0670). Weights c_t on the odd copies with sum_t c_t t = 0 remove it from every zero at once.
# Row r appears sum_t c_t times. Report far terms per effective copy, far / (sum c_t) / 2^(r/2), against unsigned copies.
# Weights: "flat" c_t = 1; "step" c_t = 1 for t <= T/2, -a above, a = sum_small t / sum_large t; "line" c_t = 1 - kappa t.
import sys, json, math
import numpy as np
MAXN = 1 << 24
s = np.ones(MAXN + 1, dtype=bool); s[:2] = False
for i in range(2, int(MAXN ** 0.5) + 1):
    if s[i]: s[i*i::i] = False
lam_n = np.zeros(MAXN + 1)
for p in np.flatnonzero(s):
    q = int(p); lp = math.log(q)
    while q <= MAXN: lam_n[q] += lp; q *= p
psi = np.cumsum(lam_n)
def e_row(y): return psi[np.floor(y).astype(int)] - psi[np.floor(y / 2).astype(int)] - y / 2
out = {}
for r in range(8, 18):
    h = 2 ** (r / 2); res = {"row_residual_over_h": round(float(e_row(np.array([2.0 ** r]))[0] / h), 4)}
    for T in (15, 63, 127):
        if T * 2 ** r > MAXN: break
        ts = np.arange(1, T + 1, 2)
        far_t = np.array([e_row(t * 2.0 ** r / np.arange(1, t)).sum() if t > 1 else 0.0 for t in ts])
        abs_t = np.array([np.abs(e_row(t * 2.0 ** r / np.arange(1, t))).sum() if t > 1 else 0.0 for t in ts])
        small = ts <= T / 2
        a = ts[small].sum() / ts[~small].sum()
        kappa = ts.sum() / (ts ** 2).sum()
        W = {"flat": np.ones(len(ts)), "step": np.where(small, 1.0, -a), "line": 1 - kappa * ts}
        rr = {}
        for name, c in W.items():
            eff = c.sum()
            rr[name] = {"eff_copies": round(float(eff), 3), "sum_ct_t": round(float((c * ts).sum()), 6),
                        "far_per_eff_copy": round(float((c * far_t).sum() / eff / h), 3),
                        "abs_per_eff_copy": round(float((np.abs(c) * abs_t).sum() / abs(eff) / h), 3)}
        res[str(T)] = rr
    out[str(r)] = res
    print(r, "row", res["row_residual_over_h"], " | ".join(
        f"T{T} " + " ".join(f"{n}:{res[str(T)][n]['far_per_eff_copy']}" for n in ("flat", "step", "line"))
        for T in (15, 63, 127) if str(T) in res))
json.dump(out, open(sys.argv[1], "w"), indent=1)
