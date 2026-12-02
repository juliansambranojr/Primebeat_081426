"""Exploratory: the prime table and the composite table, alone and as one object.
Rows from units/0596-edge-diagonal/run/pi_2pow.txt (pi(2^r), r = 0..92).
P(r,d) = tableFrom dyadicRow r d; C(r,d) = tableFrom compRow r d; T = 2^(r-1-d). Cells with d <= r-1 only."""
import sys
from math import comb, log, log2, sqrt
from collections import Counter, defaultdict
from mpmath import li, mpf

pi = [int(l) for l in open(sys.argv[1]) if l.strip()]
R = len(pi) - 1  # 92
P0 = {r: pi[r] - pi[r - 1] for r in range(1, R + 1)}
P, C, T = {}, {}, {}
for r in range(1, R + 1):
    P[r, 0] = P0[r]
for d in range(1, R):
    for r in range(d + 1, R + 1):
        P[r, d] = P[r, d - 1] - P[r - 1, d - 1]
for (r, d), v in P.items():
    T[r, d] = 2 ** (r - 1 - d)
    C[r, d] = T[r, d] - v
cells = sorted(P)

def show(title): print("\n=== " + title)

show("checks")
print("P zeros:", [(r, d) for (r, d) in cells if P[r, d] == 0])
print("C zeros:", [(r, d) for (r, d) in cells if C[r, d] == 0])
print("C(20,6) =", C[20, 6], "T(20,6) =", T[20, 6])

# ---------------- inside the prime table
show("P: share s = P/T; band 0<=s<=1; first depth leaving the band, per row")
leave = {}
for r in range(2, R + 1):
    for d in range(0, r):
        s = P[r, d] / T[r, d]
        if not (0 <= s <= 1):
            leave[r] = d; break
print("row:first-depth-out ->", " ".join(f"{r}:{leave.get(r,'-')}" for r in range(2, R + 1, 1)))
print("zeros vs frontier:", [(r, d, leave.get(r)) for (r, d) in [(2,1),(4,1),(8,3),(20,6)]])
print("frontier/r at r=30,50,70,92:", [round(leave[r]/r,3) for r in (30,50,70,92)])

show("P: near-zeros |P| <= 3 (and relative |P|/T < 1e-3 at depth >=1)")
print([(r, d, P[r, d]) for (r, d) in cells if abs(P[r, d]) <= 3 and d >= 1])
print("rel:", [(r, d, P[r, d], round(P[r,d]/T[r,d],5)) for (r, d) in cells if d >= 1 and abs(P[r, d]) / T[r, d] < 1e-3][:30])

show("P: repeated |values| > 100 within the frontier region (d <= frontier+3)")
pos = defaultdict(list)
for (r, d) in cells:
    if abs(P[r, d]) > 100 and d <= leave.get(r, r) + 3:
        pos[abs(P[r, d])].append((r, d, P[r, d]))
rep = {k: v for k, v in pos.items() if len(v) > 1}
print(len(rep), "repeated values; first 25:", sorted(rep.items())[:25])

show("P: sign changes down each depth column (rows d+1..92)")
for d in range(0, 13):
    col = [P[r, d] for r in range(d + 1, R + 1)]
    sc = sum(1 for a, b in zip(col, col[1:]) if (a > 0) != (b > 0))
    neg = [r for r in range(d + 1, R + 1) if P[r, d] < 0]
    print(f"d={d:2d} negatives={len(neg):3d} sign-changes={sc:3d} first neg rows={neg[:8]}")

show("P: parity map rows 1..32 (depth 0..31), '#' odd")
for r in range(1, 33):
    print(f"{r:2d} " + "".join("#" if P[r, d] % 2 else "." for d in range(r)))

show("P: mod 3 at depth 3^k vs rows (ParityCell check, k=1,2,3)")
for p, k in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
    q = p ** k
    ok = all((P[r, q] - (P[r, 0] - P[r - q, 0])) % p == 0 for r in range(q + 1, R + 1))
    print(f"depth {q}: cell == row_r - row_(r-{q}) mod {p} at every row: {ok}")

show("P: 2-adic valuation of cells, mean by depth (excluding zeros)")
def v2(n):
    n = abs(n); c = 0
    while n and n % 2 == 0: n //= 2; c += 1
    return c
for d in range(0, 16):
    vs = [v2(P[r, d]) for r in range(d + 1, R + 1) if P[r, d] != 0]
    print(f"d={d:2d} mean v2={sum(vs)/len(vs):.2f} max={max(vs)}")

show("P: residual table E(r,d) = cell of (row - Li row); E/2^(r/2) at depths 0..8, rows 60..92 rms")
Li = {r: li(mpf(2) ** r) - li(mpf(2) ** (r - 1)) if r > 1 else li(mpf(2)) for r in range(1, R + 1)}
E = {}
for r in range(1, R + 1): E[r, 0] = P0[r] - Li[r]
for d in range(1, R):
    for r in range(d + 1, R + 1): E[r, d] = E[r, d - 1] - E[r - 1, d - 1]
for d in range(0, 9):
    xs = [float(E[r, d]) / 2 ** (r / 2) for r in range(60, R + 1)]
    print(f"d={d} rms={sqrt(sum(x*x for x in xs)/len(xs)):.4f} min={min(xs):.4f} max={max(xs):.4f}")

# ---------------- outside: edges, row sums, antidiagonals, self-similarity
show("edges: depth-0 column (rows), edge diagonal d=r-1, its growth")
edge = [P[r, r - 1] for r in range(1, R + 1)]
print("edge r=1..20:", edge[:20])
print("|edge|^(1/r) at r=40,60,80,92:", [round(abs(edge[r-1]) ** (1 / r), 4) for r in (40, 60, 80, 92)], "1+sqrt2 =", round(1 + sqrt(2), 4))
print("edge sign pattern r=1..60:", "".join("+" if e > 0 else "-" if e < 0 else "0" for e in edge[:60]))

show("row sums S_P(r) = sum_d P(r,d), S_C(r), S_T(r)=2^r-1")
for r in (5, 10, 20, 21, 30, 40, 60, 92):
    sp = sum(P[r, d] for d in range(r)); sc = sum(C[r, d] for d in range(r))
    print(f"r={r} S_P={sp} S_C={sc} S_P+S_C={sp+sc} (2^r-1={2**r-1})")

show("fixed bottom row s = r-d (cells built from rows s..r): P along s=14 (contains (20,6))")
print([(r, r - 14, P[r, r - 14]) for r in range(14, 30)])

show("self-similarity: P(2r,2d)/P(r,d)^2 and log2|P(2r,d)| - 2 log2|P(r,d)| for small d")
for d in (0, 1, 2, 3):
    vals = [round(log2(abs(P[2 * r, d])) - 2 * log2(abs(P[r, d])), 3) for r in range(d + 2, 46) if P[r, d] and P[2*r, d]]
    print(f"d={d}:", vals[-8:])

# ---------------- both tables as one object
show("ONE OBJECT: balance 2P - T = P - C (share 1/2): zeros and sign")
B = {k: P[k] - C[k] for k in cells}
print("P == C cells:", [(r, d) for (r, d) in cells if B[r, d] == 0])
print("|P - C| <= 2:", [(r, d, B[r, d]) for (r, d) in cells if abs(B[r, d]) <= 2])
bal = {}
for r in range(2, R + 1):
    for d in range(r):
        if P[r, d] / T[r, d] >= 0.5: bal[r] = d; break
print("first depth with share >= 1/2, per row:", " ".join(f"{r}:{bal.get(r,'-')}" for r in range(2, R + 1)))

show("ONE OBJECT: C table zeros/near-zeros and its sign; C below 0 = P above T")
print("C < 0 count:", sum(1 for k in cells if C[k] < 0), " P < 0 count:", sum(1 for k in cells if P[k] < 0))
print("|C| <= 3 cells (d>=1):", [(r, d, C[r, d]) for (r, d) in cells if d >= 1 and abs(C[r, d]) <= 3][:30])

show("ONE OBJECT: the pair at the zeros and their neighbours (P | C | T)")
for (r0, d0) in [(8, 3), (20, 6)]:
    for r in range(r0 - 1, r0 + 2):
        print(r, [(P[r, d], C[r, d]) for d in range(d0 - 1, d0 + 2) if (r, d) in P])

show("ONE OBJECT: product P*C vs (T/2)^2 (balance of the split), log ratio by depth at row 92")
r = 92
print([(d, round(float(P[r, d] * C[r, d]) / (T[r, d] / 2) ** 2, 4)) for d in range(0, 30)])

show("ONE OBJECT: share s(r,d) along depth at rows 20, 40, 60, 92 (first 24 depths)")
for r in (20, 40, 60, 92):
    print(r, [round(P[r, d] / T[r, d], 3) for d in range(min(24, r))])

show("ONE OBJECT: shares that repeat exactly (P/T equal as fractions) at different cells, d>=1")
from fractions import Fraction
fs = defaultdict(list)
for (r, d) in cells:
    if d >= 1 and P[r, d] != 0:
        f = Fraction(P[r, d], T[r, d])
        if abs(f) <= 4: fs[f].append((r, d))
dup = {f: v for f, v in fs.items() if len(v) > 1}
print(len(dup), "repeated shares; up to 30:", [(str(f), v) for f, v in sorted(dup.items(), key=lambda kv: -len(kv[1]))[:30]])
