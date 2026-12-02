# Fake primes on the lattice u = i/B (u = log2 of the value); the fake integers number exactly as the real ones,
# floor(x), at every x = b^s for b in BASES (b^s <= 2^R). Lattice point i has value 2^(i/B); the count up to b^s is
# the count up to index floor(s*log2(b)*B), exact since no lattice point equals b^s for b not a power of 2.
# Breakpoints sorted; gaps never exceed one row (the powers of 2 are among them), so a product of two fake primes
# with one inside an interval lies past it, and the prime count of each interval is forced. Placement inside is free.
import sys, json, math
from mpmath import li, mpf
B, R, policy = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
alpha = float(sys.argv[5]) if len(sys.argv) > 5 else 0.0; r0 = int(sys.argv[6]) if len(sys.argv) > 6 else 10
bases = [int(b) for b in sys.argv[4].split(",")]
n_max = R * B
bp = {}  # lattice index -> real value of the breakpoint (integer b^s)
for b in bases:
    s = 1
    while b ** s <= 2 ** R:
        i = (s * B) if b == 2 else math.floor(s * math.log2(b) * B)
        if b != 2 and (b & (b - 1)) == 0: i = s * B * int(math.log2(b))
        bp.setdefault(i, b ** s); s += 1
idx = sorted(bp)
divs = [[] for _ in range(n_max + 1)]
for d in range(1, n_max + 1):
    for j in range(d, n_max + 1, d): divs[j].append(d)
p = [0] * (n_max + 1); a = [0] * (n_max + 1); a[0] = 1; sigma = [0] * (n_max + 1)
def comp(n):
    s = sum(sigma[j] * a[n - j] for j in range(1, n))
    sw = sum(d * p[d] for d in divs[n] if d != n)
    s += sw
    assert s % n == 0
    return s // n, sw
prev_i, prev_v = 0, 1
rowP = {}; out = {"B": B, "R": R, "policy": policy, "bases": bases, "intervals": len(idx)}
for i in idx:
    v = bp[i]; need = v - prev_v; pts = list(range(prev_i + 1, i + 1))
    if not pts:
        if need: out.update(broke=True, reason="no lattice point for %d integers below %d" % (need, v)); break
        prev_v = v; continue
    cs = {}; sw = {}
    for n in pts:
        cs[n], sw[n] = comp(n); sigma[n] = sw[n]
    P = need - sum(cs.values())
    if P < 0: out.update(broke=True, reason="negative primes %d in (%d, %d]" % (P, prev_v, v)); break
    if prev_v == 1: w = {B: 1.0}
    elif policy == "top": w = {pts[-1]: 1.0}
    elif policy == "bottom": w = {pts[0]: 1.0}
    else:
        sm = {n: 2 ** (n / B) / (n / B) for n in pts}; t = sum(sm.values()); w = {n: sm[n] / t for n in pts}
        if policy == "tilt" and i > r0 * B:
            w = {n: (1 - abs(alpha)) * w[n] for n in pts}
            end = pts[-1] if alpha > 0 else pts[0]; w[end] += abs(alpha)
    tot = sum(w.values()); alloc = {n: int(P * w[n] / tot) for n in w}
    for n in sorted(w, key=lambda n: -(P * w[n] / tot - alloc[n]))[:P - sum(alloc.values())]: alloc[n] += 1
    for n in pts:
        p[n] = alloc.get(n, 0); a[n] = cs[n] + p[n]; sigma[n] = sw[n] + n * p[n]
    assert sum(a[n] for n in pts) == need
    r = math.ceil(i / B); rowP[r] = rowP.get(r, 0) + P
    prev_i, prev_v = i, v
rows = {}
for r in sorted(rowP):
    if r < 2 or (r * B > prev_i): continue
    L = li(mpf(2) ** r) - li(mpf(2) ** (r - 1))
    rows[r] = {"P": rowP[r], "ratio": float(rowP[r] / L), "resid_over_sqrt": float((rowP[r] - L) / mpf(2) ** (r / 2))}
out["rows"] = rows
if rows:
    last = max(rows); out.update(last_row=last, ratio_last=round(rows[last]["ratio"], 4), resid_over_sqrt_last=round(rows[last]["resid_over_sqrt"], 2))
out.update(alpha=alpha, r0=r0)
json.dump(out, open(f"fb_{policy}{alpha}_{'-'.join(map(str, bases))}_B{B}_R{R}.json", "w"), indent=1)
print(json.dumps({k: out.get(k) for k in ["bases", "B", "policy", "alpha", "intervals", "last_row", "ratio_last", "resid_over_sqrt_last", "broke", "reason"]}))
