# Per-window adversary against the square-root bound, under exact integer counts at points s_r = 2^(floor(r/2) - k)
# apart inside row r. Real primes below 2^r0. Each window w of row r > r0 has its own push A[w] in [0, 1]: its forced
# primes sit at the smooth points, each moved the share A[w] of the way to the window's top (sign +1) or bottom (-1).
# Start with A = 1 everywhere. Place row r, then run the smooth placement (A = 0) at every later row up to R. If a later
# window's forced prime count is negative, find the row-r primes p with m*p inside it (m an earlier integer) and halve
# the push of their windows (below 1/64 it is set to 0). If a negative window has no row-r source, halve every push.
# Every tenth pass halves every push. After maxit passes, fall back to one uniform push found by bisection (passes is
# then reported negative). A = 0 is feasible by the previous row's check.
import sys, json
import numpy as np
from mpmath import li
R, sign, k, r0 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
maxit = int(sys.argv[5]) if len(sys.argv) > 5 else 40
X = 2 ** R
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

def edges_of(r):
    lo, hi = 2 ** (r - 1), 2 ** r
    s = max(1, 2 ** (r // 2 - k)); e = np.arange(lo, hi + 1, s, dtype=float)
    return e if e[-1] == hi else np.append(e, hi)

def place(r, ints, A):
    e = edges_of(r)
    P = np.diff(e) - np.diff(np.searchsorted(ints, e, side="right"))
    if (P < 0).any(): return None, e, P
    Qs = []
    for w, (x0, x1, p) in enumerate(zip(e[:-1], e[1:], P)):
        if p <= 0: continue
        base = x0 * (x1 / x0) ** ((np.arange(p) + 0.5) / p)
        a = A[w] if A is not None else 0.0
        Qs.append(base + a * (x1 - base) if sign > 0 else base - a * (base - x0))
    return (np.concatenate(Qs) if Qs else np.array([])), e, P

def first_failure(ints, r, A):
    """Place row r with pushes A, continue smoothly; return None if feasible, else the negative windows (x0, x1]."""
    Q, e, P = place(r, ints, A)
    if Q is None: return [(e[i], e[i + 1]) for i in np.nonzero(P < 0)[0]], Q
    w = add_primes(ints, Q); Qr = Q
    for t in range(r + 1, R + 1):
        Q, e, P = place(t, w, None)
        if Q is None: return [(e[i], e[i + 1]) for i in np.nonzero(P < 0)[0]], Qr
        w = add_primes(w, Q)
    return None, Qr

ints = np.array([1.0]); pi = 0; out = {"R": R, "sign": sign, "k": k, "r0": r0, "rows": {}}
for r in range(1, R + 1):
    info = {}
    if r <= r0:
        Q = real[(real > 2 ** (r - 1)) & (real <= 2 ** r)]
    else:
        e = edges_of(r); A = np.ones(len(e) - 1); it = 0
        while True:
            bad, Qr = first_failure(ints, r, A)
            if bad is None: break
            it += 1
            if it > maxit:  # fall back to one uniform push, by bisection (the per-row adversary)
                lo_a, hi_a = 0.0, 1.0
                for _ in range(7):
                    mid = (lo_a + hi_a) / 2
                    if first_failure(ints, r, np.full(len(A), mid))[0] is None: lo_a = mid
                    else: hi_a = mid
                A[:] = lo_a; it = -it; break
            if it % 10 == 0: A /= 2; A[A < 1 / 64] = 0
            src = set()
            Qtry = Qr if Qr is not None else place(r, ints, A * 0)[0]
            ms = ints[ints <= X / 2 ** (r - 1)]
            Qs_ = np.sort(Qtry)
            for x0, x1 in bad:
                a_ = np.searchsorted(Qs_, x0 / ms, side="right"); b_ = np.searchsorted(Qs_, x1 / ms, side="right")
                for i, j in zip(a_[b_ > a_], b_[b_ > a_]):
                    src.update(np.searchsorted(e, Qs_[i:j], side="left") - 1)
            if src:
                idx = np.array(sorted(src)); A[idx] /= 2; A[A < 1 / 64] = 0
            else:
                A /= 2; A[A < 1 / 64] = 0
        Q = place(r, ints, A)[0]
        info = {"A_mean": round(float(A.mean()), 4), "A_full": round(float((A == 1).mean()), 4), "passes": it}
    pi += len(Q); ints = add_primes(ints, Q)
    pr = int(pireal[2 ** r])
    out["rows"][r] = {**info, "pi": pi, "pi_real": pr, "dev_over_sqrt": round((pi - pr) / 2 ** (r / 2), 4),
                      "resid_cum_over_sqrt": round((pi - float(li(2 ** r))) / 2 ** (r / 2), 4)}
    print(r, json.dumps(out["rows"][r]), flush=True)
json.dump(out, open(f"advwin{'+' if sign > 0 else '-'}_k{k}_R{R}_r{r0}.json", "w"), indent=1)
