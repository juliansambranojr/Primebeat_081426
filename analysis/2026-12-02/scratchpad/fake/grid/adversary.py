# Greedy adversary against the square-root bound, under exact integer counts at points s_r = 2^(floor(r/2) - k)
# apart inside row r. Real primes below 2^r0. At each row r > r0 the forced prime count of every window is placed at
# the smooth points, each moved the share a_r of the way to its window's top (sign +1) or bottom (sign -1). a_r is the
# largest value in [0, 1] (bisection) such that, with a_r at row r and the smooth placement (a = 0) at every later row
# up to R, no window's forced prime count is negative. The invariant: a = 0 at row r is feasible because row r-1's
# choice was checked with a smooth continuation. Output: a_r per row; the cumulative count pi(2^r) - li(2^r) over 2^(r/2).
import sys, json
import numpy as np
from mpmath import li
R, sign, k, r0 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
steps = int(sys.argv[5]) if len(sys.argv) > 5 else 7
X = 2 ** R
sv = bytearray([1]) * (2 ** r0 + 1); sv[0] = sv[1] = 0
for i in range(2, int((2 ** r0) ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = bytearray(len(sv[i * i::i]))
real = np.array([i for i in range(2, 2 ** r0 + 1) if sv[i]], dtype=float)
sb = np.ones(X + 1, dtype=bool); sb[:2] = False
for i in range(2, int(X ** 0.5) + 1):
    if sb[i]: sb[i * i::i] = False
pireal = np.cumsum(sb)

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

def place(r, ints, a):
    lo, hi = 2 ** (r - 1), 2 ** r
    s = max(1, 2 ** (r // 2 - k)); edges = np.arange(lo, hi + 1, s, dtype=float)
    if edges[-1] != hi: edges = np.append(edges, hi)
    P = np.diff(edges) - np.diff(np.searchsorted(ints, edges, side="right"))
    if (P < 0).any(): return None, P
    Qs = []
    for x0, x1, p in zip(edges[:-1], edges[1:], P):
        if p <= 0: continue
        base = x0 * (x1 / x0) ** ((np.arange(p) + 0.5) / p)
        Qs.append(base + a * (x1 - base) if sign > 0 else base - a * (base - x0))
    return (np.concatenate(Qs) if Qs else np.array([])), P

def feasible(ints, r, a):
    Q, _ = place(r, ints, a)
    if Q is None: return False
    w = add_primes(ints, Q)
    for t in range(r + 1, R + 1):
        Q, _ = place(t, w, 0.0)
        if Q is None: return False
        w = add_primes(w, Q)
    return True

ints = np.array([1.0]); pi = 0; out = {"R": R, "sign": sign, "k": k, "r0": r0, "rows": {}}
for r in range(1, R + 1):
    if r <= r0:
        Q = real[(real > 2 ** (r - 1)) & (real <= 2 ** r)]; a = None
    else:
        lo_a, hi_a = 0.0, 1.0
        if feasible(ints, r, 1.0): lo_a = 1.0
        else:
            for _ in range(steps):
                mid = (lo_a + hi_a) / 2
                if feasible(ints, r, mid): lo_a = mid
                else: hi_a = mid
        a = lo_a
        Q, P = place(r, ints, a)
    pi += len(Q); ints = add_primes(ints, Q)
    L = float(li(2 ** r))
    out["rows"][r] = {"a": a, "pi": pi, "resid_cum_over_sqrt": round((pi - L) / 2 ** (r / 2), 4),
                     "pi_real": int(pireal[2 ** r]), "dev_over_sqrt": round((pi - int(pireal[2 ** r])) / 2 ** (r / 2), 4)}
    print(r, a, pi, int(pireal[2 ** r]), out["rows"][r]["resid_cum_over_sqrt"], out["rows"][r]["dev_over_sqrt"], flush=True)
json.dump(out, open(f"adv{'+' if sign > 0 else '-'}_k{k}_R{R}_r{r0}.json", "w"), indent=1)
