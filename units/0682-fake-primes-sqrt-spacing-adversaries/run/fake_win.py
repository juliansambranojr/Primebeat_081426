# Fake primes held to floor(x) EXACTLY at points spaced s_r = 2^(floor(r/2) - k) apart inside row r (finer than sqrt(2^r)
# by 2^k); real primes below 2^r0. A product of two fake primes with one in row r lies past row r, so a row's composites
# come from earlier rows: place the whole row's primes (forced per sub-interval), then form products once per row.
import sys, json, math
WIN = {}
import numpy as np
from mpmath import li, mpf
R, policy, k, r0 = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
shift = float(sys.argv[5]) if len(sys.argv) > 5 else 0.0  # nudge: move one real prime of row r0+1 by this share of its sub-interval
X = 2 ** R
N0 = 2 ** R if policy == 'nudge' else 2 ** r0
sv = bytearray([1]) * (N0 + 1); sv[0] = sv[1] = 0
for i in range(2, int(N0 ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = bytearray(len(sv[i * i::i]))
real = np.array([i for i in range(2, N0 + 1) if sv[i]], dtype=float)
ints = np.array([1.0]); out = {"R": R, "policy": policy, "k": k, "r0": r0, "rows": {}}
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
for r in range(1, R + 1):
    lo, hi = 2 ** (r - 1), 2 ** r
    if r <= r0:
        Q = real[(real > lo) & (real <= hi)]
    else:
        s = max(1, 2 ** (r // 2 - k)); edges = np.arange(lo, hi + 1, s, dtype=float)
        if edges[-1] != hi: edges = np.append(edges, hi)
        cnt = np.searchsorted(ints, edges, side="right"); C = np.diff(cnt); need = np.diff(edges)
        P = (need - C).astype(int)
        WIN.setdefault(r, P.copy())
        if (P < 0).any():
            bad = int(np.argmax(P < 0)); out.update(broke=True, reason=f"row {r}: negative primes {P[bad]} in ({edges[bad]:.0f}, {edges[bad+1]:.0f}]"); break
        Qs = []
        for a, b, p in zip(edges[:-1], edges[1:], P):
            if p == 0: continue
            j = np.arange(p)
            if policy == "drift":  # every prime moved the share `shift` of the way to its sub-interval's top (bottom if < 0)
                rq = real[(real > a) & (real <= b)]
                base = rq if len(rq) == p else a * (b / a) ** ((j + 0.5) / p)
                if len(rq) != p: out.setdefault("mismatch_rows", []).append(r)
                Qs.append(base + shift * (b - base) if shift >= 0 else base + shift * (base - a)); continue
            if policy == "nudge":
                rq = real[(real > a) & (real <= b)]
                if len(rq) == p:
                    rq = rq.copy()
                    if r == r0 + 1 and not out.get("moved"):
                        rq[-1] = rq[-1] + shift * (b - rq[-1]); out["moved"] = [float(real[(real > a) & (real <= b)][-1]), float(rq[-1]), float(a), float(b)]
                    Qs.append(rq); continue
                out.setdefault("mismatch_rows", []).append(r)
                Qs.append(a * (b / a) ** ((j + 0.5) / p)); continue
            if policy == "top": Qs.append(b * (1 - 1e-12 * (j + 1)))
            elif policy == "bottom": Qs.append(a * (1 + 1e-12 * (j + 1)))
            else: Qs.append(a * (b / a) ** ((j + 0.5) / p))
        Q = np.concatenate(Qs) if Qs else np.array([])
    ints = add_primes(ints, Q)
    if r >= 2:
        L = li(mpf(hi)) - li(mpf(lo))
        out["rows"][r] = {"P": int(len(Q)), "ratio": float(len(Q) / L), "resid_over_sqrt": float((len(Q) - L) / mpf(2) ** (r / 2))}
assert out.get("broke") or np.count_nonzero(ints <= X) == X
last = max(out["rows"]); out.update(last_row=last, ratio_last=round(out["rows"][last]["ratio"], 4), resid_over_sqrt_last=round(out["rows"][last]["resid_over_sqrt"], 2))
json.dump(out, open(f"ff_{policy}{shift}_k{k}_R{R}_r{r0}.json", "w"), indent=1)
print(json.dumps({x: out.get(x) for x in ["policy", "k", "moved", "last_row", "ratio_last", "resid_over_sqrt_last", "broke", "reason"]}), "|", " ".join(f"{r}:{v['resid_over_sqrt']:.2f}" for r, v in out["rows"].items() if r > r0))

np.savez(f"win_{policy}{shift}_k{k}_R{R}.npz", **{str(r): v for r, v in WIN.items()})
