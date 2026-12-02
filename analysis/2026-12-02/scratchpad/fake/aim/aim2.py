# Aimed adversary with repair. Same placement rule as aim.py. When a later window's forced count is negative, the aimed
# windows that have a product m*p inside it (m a system integer) are returned to the smooth placement (banned), and the
# whole system is rebuilt. If a negative window has no aimed source, the aimed windows of the latest earlier row are banned.
# Stops when the system is feasible to row Rtot. Reports pi(2^Rt) against the smooth baseline (phimax = 0) and the real count.
import sys, json
import numpy as np
Rtot, Rt, k, r0 = (int(v) for v in sys.argv[1:5])
phimax, sign = float(sys.argv[5]), int(sys.argv[6])
maxit = int(sys.argv[7]) if len(sys.argv) > 7 else 200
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
def run(phi, banned):
    ints = np.array([1.0]); pi = 0; rows = {}; aimed = {}
    for r in range(1, Rtot + 1):
        lo, hi = 2 ** (r - 1), 2 ** r
        if r <= r0:
            Q = real[(real > lo) & (real <= hi)]
        else:
            s = max(1, 2 ** (r // 2 - k)); e = np.arange(lo, hi + 1, s, dtype=float)
            if e[-1] != hi: e = np.append(e, hi)
            P = (np.diff(e) - np.diff(np.searchsorted(ints, e, side="right"))).astype(int)
            if (P < 0).any():
                src = set()
                for b in np.nonzero(P < 0)[0]:
                    v0, v1 = e[b], e[b + 1]
                    for key, (x0, x1) in aimed.items():
                        if np.searchsorted(ints, v1 / x0, side="left") > np.searchsorted(ints, v0 / x1, side="right"): src.add(key)
                if not src and aimed:
                    rl = max(q[0] for q in aimed); src = {q for q in aimed if q[0] == rl}
                return None, src, f"row {r}: {int((P<0).sum())} negative, min {int(P.min())}"
            tmax = np.full(len(P), -1.0); tmin = np.full(len(P), 1e300)
            if phi > 0 and r < Rt and 2 * r >= Rt + 2:
                ms = ints[(ints >= 2) & (ints <= min(Xt / lo, lo))]
                t = Xt / ms; t = t[(t > lo) & (t < hi)]
                w = np.searchsorted(e, t, side="left") - 1
                np.maximum.at(tmax, w, t); np.minimum.at(tmin, w, t)
            Qs = []
            for i, (a, b, p) in enumerate(zip(e[:-1], e[1:], P)):
                if p <= 0: continue
                x0, x1 = a, b
                if tmax[i] > 0 and (r, i) not in banned:
                    if sign > 0 and (b - tmax[i]) >= (1 - phi) * (b - a) and b > tmax[i]: x0 = tmax[i]; aimed[(r, i)] = (x0, x1)
                    elif sign < 0 and (tmin[i] - a) >= (1 - phi) * (b - a) and tmin[i] > a: x1 = tmin[i]; aimed[(r, i)] = (x0, x1)
                q = x0 * (x1 / x0) ** ((np.arange(p) + 0.5) / p)
                if x1 != b: q = np.minimum(q, x1 * (1 - 1e-12))
                if x0 != a: q = np.maximum(q, x0 * (1 + 1e-12))
                Qs.append(q)
            Q = np.concatenate(Qs) if Qs else np.array([])
        pi += len(Q); ints = add_primes(ints, Q)
        pr = int(pireal[2 ** r]); rows[r] = {"pi": pi, "pi_real": pr, "dev_over_sqrt": round((pi - pr) / 2 ** (r / 2), 4)}
    return rows, aimed, None
base, _, _ = run(0.0, set())
banned = set(); it = 0
while True:
    rows, info, why = run(phimax, banned)
    if rows is not None: break
    it += 1; banned |= info
    if it > maxit: break
out = {"args": sys.argv[1:], "passes": it, "banned": len(banned), "feasible": rows is not None}
if rows is not None:
    g = rows[Rt]["pi"] - base[Rt]["pi"]
    out.update(aimed=len(info), gain=g, gain_over_sqrt=round(g / 2 ** (Rt / 2), 4), dev_t=rows[Rt]["dev_over_sqrt"], base_dev_t=base[Rt]["dev_over_sqrt"],
               dev={r: v["dev_over_sqrt"] for r, v in rows.items() if r >= Rt - 2}, base_dev={r: v["dev_over_sqrt"] for r, v in base.items() if r >= Rt - 2})
json.dump(out, open(f"aim2_R{Rtot}_t{Rt}_k{k}_phi{phimax}_s{sign}.json", "w"), indent=1)
print(json.dumps(out), flush=True)
