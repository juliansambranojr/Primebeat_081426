# Aimed adversary. Exact integer counts at points s_r = 2^(floor(r/2) - k) apart inside row r; real primes below 2^r0.
# Target Xt = 2^Rt. For each system integer m in [mlo, mhi], the point Xt/m lies inside one window of some row r < Rt.
# sign +1: that window's forced primes are all placed above its highest such point (so m*p > Xt: fewer composites
# below Xt, so more forced primes below Xt). sign -1: all below its lowest such point. A window is aimed only if the
# part it is squeezed into is at least the share (1 - phimax) of the window. Every other window is smooth.
# Rows after Rt are smooth, up to Rtot (the lookahead). phimax = 0 is the smooth baseline.
import sys, json
import numpy as np
Rtot, Rt, k, r0 = (int(v) for v in sys.argv[1:5])
phimax, sign = float(sys.argv[5]), int(sys.argv[6])
mlo = float(sys.argv[7]) if len(sys.argv) > 7 else 2.0
mhi = float(sys.argv[8]) if len(sys.argv) > 8 else 1e18
X, Xt = 2 ** Rtot, 2 ** Rt
sb = np.ones(X + 1, dtype=bool); sb[:2] = False
for i in range(2, int(X ** 0.5) + 1):
    if sb[i]: sb[i * i::i] = False
pireal = np.cumsum(sb)
real = np.nonzero(sb[:2 ** r0 + 1])[0].astype(float)
def add_primes(ints, Q):
    G = np.array([1.0])
    for q in np.sort(Q):
        new = [G[G * q <= X] * q]
        while len(new[-1]):
            new.append(new[-1][new[-1] * q <= X] * q)
        G = np.concatenate([G] + new)
    Gn = np.sort(G[1:])
    parts = [ints[:np.searchsorted(ints, X / g, side="right")] * g for g in Gn]
    return np.sort(np.concatenate([ints] + parts))
ints = np.array([1.0]); pi = 0; out = {"args": sys.argv[1:], "rows": {}, "aimed": 0, "moved_est": 0.0}
for r in range(1, Rtot + 1):
    lo, hi = 2 ** (r - 1), 2 ** r
    if r <= r0:
        Q = real[(real > lo) & (real <= hi)]
    else:
        s = max(1, 2 ** (r // 2 - k)); e = np.arange(lo, hi + 1, s, dtype=float)
        if e[-1] != hi: e = np.append(e, hi)
        P = (np.diff(e) - np.diff(np.searchsorted(ints, e, side="right"))).astype(int)
        if (P < 0).any():
            b = int(np.argmax(P < 0)); out["broke"] = f"row {r}: {P[b]} in ({e[b]:.0f}, {e[b+1]:.0f}], {int((P<0).sum())} negative windows, min {int(P.min())}"; break
        tmax = np.full(len(P), -1.0); tmin = np.full(len(P), 1e300)
        if phimax > 0 and r < Rt and 2 * r >= Rt + 2:
            ms = ints[(ints >= mlo) & (ints <= min(mhi, Xt / lo, lo))]
            t = Xt / ms; t = t[(t > lo) & (t < hi)]
            w = np.searchsorted(e, t, side="left") - 1
            np.maximum.at(tmax, w, t); np.minimum.at(tmin, w, t)
        Qs = []
        for i, (a, b, p) in enumerate(zip(e[:-1], e[1:], P)):
            if p <= 0: continue
            x0, x1 = a, b
            if tmax[i] > 0:
                if sign > 0 and (b - tmax[i]) >= (1 - phimax) * (b - a) and b > tmax[i]:
                    x0 = tmax[i]; out["aimed"] += 1; out["moved_est"] += p * np.log(x0 / a) / np.log(b / a)
                elif sign < 0 and (tmin[i] - a) >= (1 - phimax) * (b - a) and tmin[i] > a:
                    x1 = tmin[i]; out["aimed"] += 1; out["moved_est"] += p * np.log(b / x1) / np.log(b / a)
            q = x0 * (x1 / x0) ** ((np.arange(p) + 0.5) / p)
            if x1 != b: q = np.minimum(q, x1 * (1 - 1e-12))
            if x0 != a: q = np.maximum(q, x0 * (1 + 1e-12))
            Qs.append(q)
        Q = np.concatenate(Qs) if Qs else np.array([])
    pi += len(Q); ints = add_primes(ints, Q)
    pr = int(pireal[2 ** r])
    out["rows"][r] = {"pi": pi, "pi_real": pr, "dev_over_sqrt": round((pi - pr) / 2 ** (r / 2), 4)}
out["moved_est"] = round(out["moved_est"], 1)
json.dump(out, open(f"aim_R{Rtot}_t{Rt}_k{k}_phi{phimax}_s{sign}_m{mlo:g}-{mhi:g}.json", "w"), indent=1)
print(json.dumps({"args": out["args"], "aimed": out["aimed"], "moved_est": out["moved_est"], "broke": out.get("broke"),
                  "dev": {r: v["dev_over_sqrt"] for r, v in out["rows"].items() if r > r0}, "pi_t": out["rows"].get(Rt, {}).get("pi")}))
