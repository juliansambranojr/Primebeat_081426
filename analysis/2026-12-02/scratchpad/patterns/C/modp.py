import sys, math
from collections import Counter, defaultdict

SRC = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
OUT = "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/C/"
pi = [int(x) for x in open(SRC).read().split()]
assert len(pi) == 93
R = 92
N = [0] + [pi[m] - pi[m-1] for m in range(1, R+1)]

# T[r][d] for 0<=d<=r via backward differences
T = {}
for r in range(0, R+1):
    T[(r, 0)] = N[r]
for d in range(0, R):
    for r in range(d+1, R+1):
        T[(r, d+1)] = T[(r, d)] - T[(r-1, d)]
# sanity: binomial formula at some cells
for (r, d) in [(20, 6), (50, 17), (92, 91)]:
    s = sum((-1)**k * math.comb(d, k) * N[r-k] for k in range(d+1))
    assert s == T[(r, d)]
cells = [(r, d) for r in range(2, R+1) for d in range(1, r)]
zeros = [c for c in cells if T[c] == 0]
C = {c: 2**(c[0]-1-c[1]) - T[c] for c in cells}

PR = [p for p in range(2, 51) if all(p % q for q in range(2, int(p**.5)+1))]
SYM = "0123456789ABC"

def grid(p, r0, r1, f=T):
    lines = []
    lines.append("   r\\d " + "".join(str(d % 10) for d in range(1, r1)))
    for r in range(r0, r1+1):
        row = "".join((("." if f[(r, d)] % p == 0 else SYM[f[(r, d)] % p]) if d < r else " ") for d in range(1, r))
        lines.append(f"{r:4d}   " + row)
    return "\n".join(lines)

out1 = open(OUT + "pattern1_modp.txt", "w")
def P1(*a):
    print(*a, file=out1)

P1("zero cells (T==0):", zeros)
P1("cells total:", len(cells))
for p in [2, 3, 5, 7, 11, 13]:
    P1("=" * 100)
    P1(f"p = {p}   ('.' = residue 0, digits/letters = residue)")
    Nm = [N[m] % p for m in range(1, R+1)]
    P1("N(m) mod p, m=1..92:", "".join(SYM[x] for x in Nm))
    P1("N(m) mod p residue counts:", dict(sorted(Counter(Nm).items())))
    # periodicity of N mod p: best period match (m>=10)
    best = []
    seq = Nm[9:]
    for per in range(1, 41):
        agree = sum(seq[i] == seq[i+per] for i in range(len(seq)-per))
        best.append((agree/(len(seq)-per), per))
    best.sort(reverse=True)
    P1("N mod p self-agreement at shift (m>=10), top 5 [frac, shift]:", [(round(a, 3), s) for a, s in best[:5]], " chance =", round(1/p, 3))
    # zero density
    z = sum(1 for c in cells if T[c] % p == 0)
    P1(f"cells == 0 mod {p}: {z} of {len(cells)} = {z/len(cells):.4f} (1/p = {1/p:.4f})")
    # zero density by depth class: by Lucas, depth d = p^k gives T(r,p^k) = N(r)-N(r-p^k) mod p
    chk = 0; tot = 0
    for k in range(1, 7):
        q = p**k
        if q >= R: break
        for r in range(q+1, R+1):
            tot += 1
            chk += ((T[(r, q)] - (N[r] - N[r-q])) % p == 0)
    P1(f"Lucas check T(r,p^k) == N(r)-N(r-p^k) mod p: {chk}/{tot}")
    # Lucas factorisation check: Delta^d = prod over base-p digits Delta_{p^j}^{a_j}
    # general check: T(r,d) mod p == sum_k (-1)^k (C(d,k) mod p via Lucas) N(r-k)
    def lucas(n, k):
        res = 1
        while n or k:
            a, b = n % p, k % p
            if b > a: return 0
            res = res * math.comb(a, b) % p
            n //= p; k //= p
        return res
    bad = sum(1 for (r, d) in cells if (sum((-1)**k * lucas(d, k) * N[r-k] for k in range(d+1)) - T[(r, d)]) % p)
    P1(f"Lucas-form mismatches mod {p}: {bad}")
    # zero fraction per depth, compact
    zd = []
    for d in range(1, R):
        col = [T[(r, d)] % p == 0 for r in range(d+1, R+1)]
        zd.append((d, sum(col), len(col)))
    P1("zeros-mod-p per depth d (d:zeros/len), depths 1..91:")
    P1("  " + " ".join(f"{d}:{a}/{b}" for d, a, b in zd))
    # zero fraction along diagonals r-d = j
    zj = []
    for j in range(1, R):
        diag = [T[(d+j, d)] % p == 0 for d in range(1, R-j+1)]
        zj.append((j, sum(diag), len(diag)))
    P1("zeros-mod-p per offset j=r-d (j:zeros/len):")
    P1("  " + " ".join(f"{j}:{a}/{b}" for j, a, b in zj))
    # depths where the column mod p equals a shifted column (repeats), d up to 40
    # count columns d with all-zero residues for r in some long run
    runs = []
    for d in range(1, R):
        best_run = cur = 0
        for r in range(d+1, R+1):
            if T[(r, d)] % p == 0:
                cur += 1; best_run = max(best_run, cur)
            else:
                cur = 0
        runs.append(best_run)
    P1("longest run of 0-mod-p down each column, top 8 (d, run):", sorted(enumerate(runs, 1), key=lambda x: -x[1])[:8])
    rruns = []
    for r in range(2, R+1):
        best_run = cur = 0
        for d in range(1, r):
            if T[(r, d)] % p == 0:
                cur += 1; best_run = max(best_run, cur)
            else:
                cur = 0
        rruns.append((r, best_run))
    P1("longest run of 0-mod-p along each row, top 8 (r, run):", sorted(rruns, key=lambda x: -x[1])[:8])
    # 'triangle' detection: maximal all-zero-mod-p triangles  {(r',d') : r0<=r', d'<=d0 ... }
    # detect upright triangles: cells (r,d) such that a block (r..r+k, d..d+k with d'<r') is all zero
    tri = Counter()
    for (r, d) in cells:
        k = 0
        while True:
            ok = True
            for i in range(k+1):
                for jj in range(k+1-i):
                    c = (r+i, d+jj)
                    if c[0] > R or not (1 <= c[1] < c[0]) or T[c] % p != 0:
                        ok = False; break
                if not ok: break
            if not ok: break
            k += 1
        if k >= 2: tri[k] += 1
    P1("0-mod-p triangular blocks (top-left corner count by side k>=2):", dict(sorted(tri.items())))
    P1("--- grid rows 2..30 ---")
    P1(grid(p, 2, 30))
    P1("--- grid rows 2..92 ---")
    P1(grid(p, 2, 92))
out1.close()

# ---------------- pattern 2 ----------------
out2 = open(OUT + "pattern2_overlap.txt", "w")
def P2(*a):
    print(*a, file=out2)

def divs(v):
    if v == 0: return PR[:]
    return [p for p in PR if v % p == 0]
W = {c: divs(T[c]) for c in cells}
om = {c: len(W[c]) for c in cells}
prod = {c: math.prod(W[c]) for c in cells}
nz = [c for c in cells if T[c] != 0]

# baseline 1: independent 1/p
dist = [1.0]
for p in PR:
    q = 1/p
    new = [0.0]*(len(dist)+1)
    for k, v in enumerate(dist):
        new[k] += v*(1-q); new[k+1] += v*q
    dist = new
P2("primes p<=50:", PR, "count", len(PR))
P2("zero cells (all 15 primes, excluded below):", zeros)
P2("nonzero cells:", len(nz))
obs = Counter(om[c] for c in nz)
P2("omega_50 distribution, nonzero cells (k: observed, expected under independent 1/p):")
for k in range(0, 9):
    P2(f"  {k}: {obs.get(k,0):5d}   {dist[k]*len(nz):8.1f}")
P2("  mean observed", round(sum(om[c] for c in nz)/len(nz), 4), " mean expected", round(sum(1/p for p in PR), 4))
# per-prime divisibility frac
P2("per prime: fraction of nonzero cells divisible (obs vs 1/p):")
P2("  " + " ".join(f"{p}:{sum(1 for c in nz if T[c]%p==0)/len(nz):.3f}/{1/p:.3f}" for p in PR))

# baseline 2: size matched: uniform integer in [1,M], M=|v|: P(p|n)=floor(M/p)/M, independence assumed
def sizeexp(v):
    M = abs(v)
    return sum((M//p)/M for p in PR)
P2("size-matched expected mean (uniform in [1,|v|], sum floor(|v|/p)/|v|):", round(sum(sizeexp(T[c]) for c in nz)/len(nz), 4))

# near diagonal vs far: offset j=r-d
P2("by offset j=r-d bins: (bin, n, mean obs, mean indep 1/p, mean size-matched, count omega>=4)")
for lo, hi in [(1, 1), (2, 2), (3, 3), (4, 5), (6, 10), (11, 20), (21, 40), (41, 91)]:
    cs = [c for c in nz if lo <= c[0]-c[1] <= hi]
    if not cs: continue
    P2(f"  j {lo}-{hi}: n={len(cs)} obs={sum(om[c] for c in cs)/len(cs):.3f} indep={sum(1/p for p in PR):.3f} size={sum(sizeexp(T[c]) for c in cs)/len(cs):.3f} ge4={sum(1 for c in cs if om[c]>=4)}")
P2("by depth d bins:")
for lo, hi in [(1, 1), (2, 3), (4, 6), (7, 10), (11, 20), (21, 40), (41, 91)]:
    cs = [c for c in nz if lo <= c[1] <= hi]
    P2(f"  d {lo}-{hi}: n={len(cs)} obs={sum(om[c] for c in cs)/len(cs):.3f} size={sum(sizeexp(T[c]) for c in cs)/len(cs):.3f} ge4={sum(1 for c in cs if om[c]>=4)}")

# top cells by omega
top = sorted(nz, key=lambda c: (-om[c], c))[:30]
P2("nonzero cells with largest omega (r,d,omega,primes,T):")
for c in top:
    if om[c] < 4: break
    P2(f"  {c} {om[c]} {W[c]} T={T[c]}")
P2("cells with omega>=5:", [c for c in nz if om[c] >= 5])
P2("count omega>=4:", sum(1 for c in nz if om[c] >= 4), " expected indep:", round(sum(dist[4:])*len(nz), 1))
P2("count omega>=5:", sum(1 for c in nz if om[c] >= 5), " expected indep:", round(sum(dist[5:])*len(nz), 1))
# product of primes: cells with largest squarefree-small-prime product
tp = sorted(nz, key=lambda c: -prod[c])[:15]
P2("largest products of dividing primes <=50:", [(c, prod[c]) for c in tp])

# piles: 3x3 neighbourhood sum of omega (nonzero cells only, mean over valid neighbours)
def nb(c, rad=1):
    r, d = c
    return [(r+i, d+j) for i in range(-rad, rad+1) for j in range(-rad, rad+1)
            if (i or j) and 1 <= d+j < r+i <= R and T[(r+i, d+j)] != 0]
piles = []
for c in cells:
    ns = nb(c) + ([c] if T[c] != 0 else [])
    if len(ns) >= 5:
        piles.append((sum(om[x] for x in ns)/len(ns), c, len(ns)))
piles.sort(reverse=True)
P2("top 15 3x3 neighbourhoods by mean omega (mean, centre, n cells):")
for m, c, n in piles[:15]:
    P2(f"  {m:.3f} {c} n={n}")
allm = [m for m, _, _ in piles]
P2("3x3 mean omega over all centres: mean", round(sum(allm)/len(allm), 3))
for z in zeros:
    ns = nb(z)
    m = sum(om[x] for x in ns)/len(ns) if ns else float('nan')
    rank = sum(1 for x in allm if x > m)
    P2(f"zero {z}: 3x3 neighbour mean omega {m:.3f} over {len(ns)} cells; centres with higher mean: {rank} of {len(allm)}")
    for rad in (2, 3):
        ns = nb(z, rad)
        P2(f"   radius {rad}: n={len(ns)} mean omega {sum(om[x] for x in ns)/len(ns):.3f}  size-matched {sum(sizeexp(T[x]) for x in ns)/len(ns):.3f}")

# windows around each zero: before (rows r0-6..r0-1) and after (rows r0+1..r0+6), depths d0-3..d0+3
def window(z, rows_before=6, rows_after=6, dw=3):
    r0, d0 = z
    P2("-" * 90)
    P2(f"window around zero {z}: omega grid (rows r, depths d0-{dw}..d0+{dw}); '*' = true zero, ' ' = no cell")
    ds = list(range(max(1, d0-dw), d0+dw+1))
    P2("    r\\d " + " ".join(f"{d:3d}" for d in ds))
    for r in range(max(2, r0-rows_before), min(R, r0+rows_after)+1):
        row = []
        for d in ds:
            if not (1 <= d < r): row.append("   ")
            elif T[(r, d)] == 0: row.append("  *")
            else: row.append(f"{om[(r, d)]:3d}")
        P2(f"   {r:3d}  " + " ".join(row))
    for lab, rs in [("before", range(max(2, r0-rows_before), r0)), ("same row", [r0]), ("after", range(r0+1, min(R, r0+rows_after)+1))]:
        cs = [(r, d) for r in rs for d in ds if 1 <= d < r and T[(r, d)] != 0]
        if not cs: P2(f"  {lab}: no cells"); continue
        P2(f"  {lab}: n={len(cs)} mean omega {sum(om[c] for c in cs)/len(cs):.3f}  size-matched {sum(sizeexp(T[c]) for c in cs)/len(cs):.3f}  indep {sum(1/p for p in PR):.3f}  omega>=3: {sum(1 for c in cs if om[c]>=3)}")
    # column d0 itself
    col = [(r, om[(r, d0)] if T[(r, d0)] else '*', W[(r, d0)] if T[(r, d0)] else 'all') for r in range(max(d0+1, r0-6), min(R, r0+6)+1)]
    P2(f"  column d={d0} near r0 (r, omega, primes):", col)
    row = [(d, om[(r0, d)] if T[(r0, d)] else '*', W[(r0, d)] if T[(r0, d)] else 'all') for d in range(max(1, d0-4), min(r0-1, d0+4)+1)]
    P2(f"  row r={r0} near d0 (d, omega, primes):", row)

for z in zeros:
    window(z)
# requested fixed window rows 14-26, depths 3-9
P2("=" * 90)
P2("fixed window rows 14-26, depths 3-9: omega grid ('*' true zero) and products")
P2("    r\\d " + " ".join(f"{d:3d}" for d in range(3, 10)))
for r in range(14, 27):
    P2(f"   {r:3d}  " + " ".join(("  *" if T[(r, d)] == 0 else f"{om[(r, d)]:3d}") for d in range(3, 10)))
P2("products:")
for r in range(14, 27):
    P2(f"   {r:3d}  " + " ".join(("     *" if T[(r, d)] == 0 else f"{prod[(r, d)]:6d}") for d in range(3, 10)))
P2("T values rows 14-26, depths 3-9:")
for r in range(14, 27):
    P2(f"   {r:3d}  " + " ".join(f"{T[(r, d)]:7d}" for d in range(3, 10)))
fw = [(r, d) for r in range(14, 27) for d in range(3, 10) if T[(r, d)] != 0]
P2(f"fixed window: n={len(fw)} mean omega {sum(om[c] for c in fw)/len(fw):.3f} size-matched {sum(sizeexp(T[c]) for c in fw)/len(fw):.3f}")
for lab, rs in [("rows 14-19", range(14, 20)), ("row 20", [20]), ("rows 21-26", range(21, 27))]:
    cs = [(r, d) for r in rs for d in range(3, 10) if T[(r, d)] != 0]
    P2(f"  {lab}: n={len(cs)} mean omega {sum(om[c] for c in cs)/len(cs):.3f} size-matched {sum(sizeexp(T[c]) for c in cs)/len(cs):.3f}")

# composite cell summary
nzC = [c for c in cells if C[c] != 0]
omC = Counter(len(divs(C[c])) for c in nzC)
P2("=" * 90)
P2("composite cell C: zero C cells:", [c for c in cells if C[c] == 0])
P2("C omega distribution (nonzero):", dict(sorted(omC.items())), " mean", round(sum(k*v for k, v in omC.items())/len(nzC), 4))
out2.close()
print("ok", len(cells), zeros)
