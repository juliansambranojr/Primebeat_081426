# Stage 2: patterns 1-3 on the cached factorizations. Exploratory only.
import json, math, random, collections, sys
OUT = "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/B/"
J = json.load(open(OUT + "factors.json"))
N = J["N"]; R = 92
def load(name):
    out = {}
    for key, (v, f, ok) in J[name].items():
        r, d = map(int, key.split(","))
        fac = {} if f is None else {(int(p) if not p.startswith("U") else "U" + p[1:]): e for p, e in f}
        out[(r, d)] = (int(v), fac, ok)
    return out
P, Cc, Rn = load("cells"), load("comp"), load("rand")
cells = sorted(P)
ZEROS = [(2, 1), (4, 1), (8, 3), (20, 6)]
TV = {k: P[k][0] for k in cells}
CV = {k: Cc[k][0] for k in cells}
RV = {k: Rn[k][0] for k in Rn}

def pr(*a): print(*a)
pr("# patterns B, exploratory; skipped (unfactored within %.1fs):" % J["tlim"], J["skipped"], "factor secs %.0f" % J["secs"])
pr("cells", len(cells), "zeros", [k for k in cells if TV[k] == 0])

def primes_of(n):
    n = abs(n); out = set()
    p = 2
    while p * p <= n and p < 10**6:
        while n % p == 0: out.add(p); n //= p
        p += 1
    if n > 1: out.add(n if n < 10**12 else "big")
    return out

# ---------------- Pattern 1 ----------------
pr("\n## Pattern 1: shared factors between Pascal neighbours")
pr("edge types: L=(r,d)-(r-1,d)  V=(r,d)-(r,d+1)  D=(r,d)-(r-1,d-1); pairs with a zero cell excluded")
def edges(keys):
    ks = set(keys); out = []
    for (r, d) in keys:
        for t, n in (("L", (r - 1, d)), ("V", (r, d + 1)), ("D", (r - 1, d - 1))):
            if n in ks: out.append((t, (r, d), n))
    return out
E = edges(cells)
def edge_stats(V, E):
    st = collections.defaultdict(lambda: [0, 0, 0, collections.Counter()])
    for t, a, b in E:
        if V[a] == 0 or V[b] == 0: continue
        g = math.gcd(V[a], V[b]); s = st[t]; s[0] += 1
        if g > 1: s[1] += 1
        go = g
        while go % 2 == 0: go //= 2
        if go > 1: s[2] += 1
        for p in (2, 3, 5, 7, 11, 13):
            if g % p == 0: s[3][p] += 1
    return st
def show(st, label):
    for t in "LVD":
        n, g1, go, c = st[t]
        pr(f"  {label:9s} {t}: pairs {n}  gcd>1 {g1} ({g1/n:.3f})  odd part>1 {go} ({go/n:.3f})  " +
           " ".join(f"p{p}:{c[p]/n:.3f}" for p in (2, 3, 5, 7, 11, 13)))
show(edge_stats(TV, E), "table")
show(edge_stats(CV, E), "composite")
RVfull = {k: RV.get(k, 0) for k in cells}
show(edge_stats(RVfull, E), "random")
# shuffled baseline
rng = random.Random(7)
vals = [TV[k] for k in cells]
acc = collections.defaultdict(lambda: [0, 0, 0, collections.Counter()])
NS = 20
for _ in range(NS):
    rng.shuffle(vals); SV = dict(zip(cells, vals)); st = edge_stats(SV, E)
    for t in "LVD":
        for i in range(3): acc[t][i] += st[t][i]
        acc[t][3].update(st[t][3])
for t in "LVD":
    for i in range(3): acc[t][i] /= NS
    for p in acc[t][3]: acc[t][3][p] /= NS
show(acc, "shuffled")

pr("\n### runs and clusters of cells divisible by p (nonzero cells only)")
def runs_and_comp(V, p):
    div = {k for k in cells if V[k] != 0 and V[k] % p == 0}
    best = {}
    for t, step in (("L", (1, 0)), ("V", (0, 1)), ("D", (1, 1))):
        m, where = 0, None
        for k in div:
            prev = (k[0] - step[0], k[1] - step[1])
            if prev in div: continue
            L, cur = 1, k
            while (cur[0] + step[0], cur[1] + step[1]) in div:
                cur = (cur[0] + step[0], cur[1] + step[1]); L += 1
            if L > m: m, where = L, (k, cur)
        best[t] = (m, where)
    seen, comps = set(), []
    for k in div:
        if k in seen: continue
        stack, comp = [k], []
        seen.add(k)
        while stack:
            c = stack.pop(); comp.append(c); r, d = c
            for n in ((r-1, d), (r+1, d), (r, d-1), (r, d+1), (r-1, d-1), (r+1, d+1)):
                if n in div and n not in seen: seen.add(n); stack.append(n)
        comps.append(comp)
    comps.sort(key=len, reverse=True)
    return len(div), best, comps
for p in (2, 3, 5, 7, 11, 13):
    n, best, comps = runs_and_comp(TV, p)
    # shuffled
    sh = []
    for s in range(NS):
        rng.shuffle(vals); SV = dict(zip(cells, vals)); n2, b2, c2 = runs_and_comp(SV, p)
        sh.append((b2["L"][0], b2["V"][0], b2["D"][0], len(c2[0]) if c2 else 0))
    nr, br, cr = runs_and_comp(RVfull, p)
    avg = [sum(x[i] for x in sh) / NS for i in range(4)]
    pr(f"  p={p}: table divisible {n}/{len(cells)-4}; longest run L {best['L'][0]} {best['L'][1]}  V {best['V'][0]} {best['V'][1]}  D {best['D'][0]} {best['D'][1]}; largest cluster {len(comps[0])}")
    pr(f"        shuffled mean: run L {avg[0]:.1f} V {avg[1]:.1f} D {avg[2]:.1f} cluster {avg[3]:.1f};  random: divisible {nr} run L {br['L'][0]} V {br['V'][0]} D {br['D'][0]} cluster {len(cr[0]) if cr else 0}")

# ---------- windows ----------
def window(z):
    r0, d0 = z
    if z == (20, 6): rows, deps = range(14, 27), range(3, 10)
    else: rows, deps = range(max(2, r0 - 6), r0 + 7), range(max(1, d0 - 3), d0 + 4)
    return [(r, d) for r in rows for d in deps if 1 <= d < r <= R], rows, deps
def vp(x, p):
    if x == 0: return "*"
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
def fstr(k, D):
    v, f, ok = D[k]
    if v == 0: return "0"
    s = "-" if v < 0 else ""
    parts = []
    for p in sorted(f, key=lambda q: (isinstance(q, str), q if isinstance(q, int) else 0)):
        parts.append(f"{p}^{f[p]}" if f[p] > 1 else f"{p}")
    return s + "*".join(parts) if parts else s + "1"

pr("\n### windows around each zero (rows in window; depth columns)")
for z in ZEROS:
    ks, rows, deps = window(z); kset = set(ks)
    pr(f"\n--- zero {z}: rows {rows.start}-{rows.stop-1}, depths {deps.start}-{deps.stop-1}")
    pr("prime cells, factored (row: depth=value=factors)")
    for r in rows:
        line = [f"d{d}:{TV[(r,d)]}={fstr((r,d),P)}" for d in deps if (r, d) in kset]
        if line: pr(f"  r{r}: " + " | ".join(line))
    for p in (7,) if z == (20, 6) else (3, 5, 7):
        pr(f"v_{p} grid, prime cells (rows down, depths {list(deps)}); '.' outside table")
        for r in rows:
            pr(f"  r{r:2d}: " + " ".join(f"{str(vp(TV[(r,d)],p)) if (r,d) in kset else '.':>2}" for d in deps))
        pr(f"v_{p} grid, composite cells")
        for r in rows:
            pr(f"  r{r:2d}: " + " ".join(f"{str(vp(CV[(r,d)],p)) if (r,d) in kset else '.':>2}" for d in deps))
    # gcd edges before / after
    Ew = edges(ks); bins = collections.defaultdict(lambda: [0, 0, 0])
    sharing = []
    for t, a, b in Ew:
        if TV[a] == 0 or TV[b] == 0: continue
        rs = (a[0], b[0])
        side = "before" if max(rs) < z[0] else ("after" if min(rs) > z[0] else "at")
        g = math.gcd(TV[a], TV[b]); go = g
        while go % 2 == 0: go //= 2
        bins[side][0] += 1; bins[side][1] += g > 1; bins[side][2] += go > 1
        if go > 1: sharing.append((t, a, b, sorted(primes_of(go), key=str)))
    for side in ("before", "at", "after"):
        n, g1, go = bins[side]
        if n: pr(f"  {side:6s}: pairs {n} gcd>1 {g1} ({g1/n:.2f}) odd gcd>1 {go} ({go/n:.2f})")
    pr("  pairs sharing an odd prime: " + "; ".join(f"{t}{a}-{b}:{ps}" for t, a, b, ps in sharing))
    if z == (20, 6):
        pr("  cells divisible by 7 in window (prime cells): " + " ".join(str(k) for k in ks if TV[k] and TV[k] % 7 == 0))
        pr("  cells divisible by 7 in window (composite): " + " ".join(str(k) for k in ks if CV[k] and CV[k] % 7 == 0))
        n7, b7, c7 = runs_and_comp(TV, 7)
        for comp in c7:
            if any(c in kset for c in comp) and len(comp) > 1:
                pr("  7-cluster touching window:", sorted(comp))

# ---------------- Pattern 2 ----------------
from_fac = lambda D: {k: D[k] for k in D if D[k][0] != 0}
SP = [p for p in range(2, 1000) if all(p % q for q in range(2, int(p**.5) + 1))]
def isp(n):
    if n < 2: return False
    for p in SP[:50]:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SP[:20]:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def twin_flags(v, f):
    x = abs(v); fl = {}
    fl["twin_prime"] = isp(x) and (isp(x - 2) or isp(x + 2))
    s = math.isqrt(x + 1)
    fl["twin_product"] = s * s == x + 1 and isp(s - 1) and isp(s + 1)
    ps = {p for p in f if isinstance(p, int)}
    fl["twin_pair_in_factors"] = any(p + 2 in ps for p in ps)
    fl["twin_pair_odd_gt3"] = any(p + 2 in ps and p > 3 for p in ps)
    fl["any_factor_is_twin"] = any(isp(p - 2) or isp(p + 2) for p in ps if p > 2)
    return fl
pr("\n## Pattern 2: twin primes")
def twin_count(D, label, keys=None):
    keys = keys if keys is not None else [k for k in D if D[k][0] != 0]
    c = collections.Counter(); lists = collections.defaultdict(list)
    for k in keys:
        v, f, ok = D[k]
        for name, b in twin_flags(v, f).items():
            if b: c[name] += 1; lists[name].append(k)
    pr(f"  {label:10s} n={len(keys)} " + " ".join(f"{n}:{c[n]}" for n in ("twin_prime", "twin_product", "twin_pair_in_factors", "twin_pair_odd_gt3", "any_factor_is_twin")))
    return lists
nz = [k for k in cells if TV[k] != 0]
Lt = twin_count(P, "table", nz)
twin_count(Rn, "random", nz)
twin_count(Cc, "composite", [k for k in cells if CV[k] != 0])
for lo, hi in ((0, 10), (10, 20), (20, 40), (40, 200)):
    ks = [k for k in nz if lo <= abs(TV[k]).bit_length() < hi]
    pr(f"  bits [{lo},{hi}):"); twin_count(P, " table", ks); twin_count(Rn, " random", ks)
pr("  table twin_prime cells: " + " ".join(f"{k}={TV[k]}" for k in sorted(Lt["twin_prime"])))
pr("  table twin_product cells: " + " ".join(f"{k}={TV[k]}={fstr(k,P)}" for k in sorted(Lt["twin_product"])))
pr("  table twin_pair_odd_gt3 cells: " + " ".join(f"{k}={fstr(k,P)}" for k in sorted(Lt["twin_pair_odd_gt3"])))
for z in ZEROS:
    ks, rows, deps = window(z)
    pr(f"  window {z}:")
    for side, sel in (("before", lambda r: r < z[0]), ("at", lambda r: r == z[0]), ("after", lambda r: r > z[0])):
        kk = [k for k in ks if sel(k[0]) and TV[k] != 0]
        hits = []
        for k in kk:
            fl = twin_flags(TV[k], P[k][1])
            tags = [n for n in ("twin_prime", "twin_product", "twin_pair_odd_gt3") if fl[n]]
            if tags: hits.append(f"{k}={TV[k]}[{','.join(tags)}]")
        pr(f"    {side}: {len(kk)} cells, {len(hits)} hits: " + " ".join(hits))

# ---------------- Pattern 3 ----------------
pr("\n## Pattern 3: factorials and binomials")
def maxfact(x):
    x = abs(x); k = 1
    while x % math.factorial(k + 1) == 0: k += 1
    return k
for label, D in (("table", P), ("random", Rn), ("composite", Cc)):
    ks = [k for k in cells if k in D and D[k][0] != 0]
    c = collections.Counter(maxfact(D[k][0]) for k in ks)
    pr(f"  max k with k!|x, {label}: " + " ".join(f"k{k}:{c[k]}" for k in sorted(c)))
mk = sorted(((math.log(math.factorial(maxfact(TV[k]))) / math.log(abs(TV[k])), k) for k in nz if abs(TV[k]) > 1 and maxfact(TV[k]) >= 3), reverse=True)
pr("  top cells by log(k!)/log|x| (k>=3): " + " ".join(f"{k}={TV[k]} k={maxfact(TV[k])} {q:.2f}" for q, k in mk[:15]))
mkr = sorted(((math.log(math.factorial(maxfact(RV[k]))) / math.log(abs(RV[k])), k) for k in nz if abs(RV[k]) > 1 and maxfact(RV[k]) >= 3), reverse=True)
for th in (0.3, 0.5):
    pr(f"  cells with k>=3 and ratio>={th}: table {sum(q >= th for q, _ in mk)}, random {sum(q >= th for q, _ in mkr)}")
FACT = [math.factorial(k) for k in range(2, 40)]
def binom_hit(x, tol):
    """C(n,k) with 2<=k<=n/2 within tol of x; returns list"""
    hits = []
    for k in range(2, 60):
        if math.comb(2 * k, k) > x + tol: break
        lo, hi = 2 * k, 2 * k
        while math.comb(hi, k) < x: hi *= 2
        while lo < hi:
            m = (lo + hi) // 2
            if math.comb(m, k) < x: lo = m + 1
            else: hi = m
        for n in (lo - 1, lo):
            if n >= 2 * k and abs(math.comb(n, k) - x) <= tol: hits.append((n, k, math.comb(n, k) - x))
    return hits
for label, V in (("table", TV), ("random", RV)):
    ks = [k for k in nz]
    fe = [k for k in ks if abs(V[k]) in FACT]
    fn = [k for k in ks if any(abs(abs(V[k]) - f) <= max(1, f // 1000) for f in FACT) and abs(V[k]) > 2]
    b0 = [k for k in ks if abs(V[k]) > 5 and binom_hit(abs(V[k]), 0)]
    b0k3 = [k for k in ks if abs(V[k]) > 5 and any(h[1] >= 3 for h in binom_hit(abs(V[k]), 0))]
    b1k3 = [k for k in ks if abs(V[k]) > 5 and any(h[1] >= 3 for h in binom_hit(abs(V[k]), 1))]
    pr(f"  {label}: |x|=k! {len(fe)}; |x| within max(1,k!/1000) of k! (|x|>2) {len(fn)}; |x|=C(n,k) k>=2 {len(b0)}; k>=3 {len(b0k3)}; within 1 of C(n,k) k>=3 {len(b1k3)}")
    if label == "table":
        pr("    factorial-near cells: " + " ".join(f"{k}={V[k]}" for k in sorted(fn)))
        pr("    binomial k>=3 (within 1) cells: " + " ".join(f"{k}={V[k]}:{binom_hit(abs(V[k]),1)}" for k in sorted(b1k3)))
        pr("    binomial k=2 exact cells (|x|>5), count by bits<12: " + str(sum(abs(V[k]).bit_length() < 12 for k in b0)) + " of " + str(len(b0)) +
           "; listed: " + " ".join(f"{k}={V[k]}" for k in sorted(b0) if abs(V[k]) > 1000))

pr("\n### depth-6 binomial weights 1,6,15,20,15,6,1 (T(r,6)=sum_j (-1)^j C(6,j) N(r-j))")
for d, label in ((6, "depth6"),):
    pass
def divfrac(keys, V, m): ks = [k for k in keys if V[k] != 0]; return sum(V[k] % m == 0 for k in ks) / len(ks)
for m in (2, 4, 8, 3, 9, 5, 25, 7):
    row = []
    for d in (5, 6, 7):
        ks = [k for k in cells if k[1] == d]
        row.append(f"d{d} table {divfrac(ks, TV, m):.3f} rand {divfrac(ks, RVfull, m):.3f}")
    allk = cells
    pr(f"  frac divisible by {m}: " + "; ".join(row) + f"; all depths table {divfrac(allk, TV, m):.3f} rand {divfrac(allk, RVfull, m):.3f}")
for z in ZEROS:
    r0, d0 = z
    pr(f"  zero {z}: weights C({d0},j); terms (-1)^j C(d0,j) N(r0-j):")
    for j in range(d0 + 1):
        n = N[r0 - j]
        pr(f"    j={j} C={math.comb(d0,j)} N({r0-j})={n} = {'*'.join(map(str, sorted(primes_of(n)))) if n > 1 else n} ; term {(-1)**j*math.comb(d0,j)*n}")
pr("  window (20,6) depth-6 cells rows 14-26 with gcd(cell, 60) and factors:")
for r in range(14, 27):
    k = (r, 6)
    pr(f"    {k}: {TV[k]} = {fstr(k,P)}; gcd60 {math.gcd(TV[k],60)}; composite {CV[k]} = {fstr(k,Cc)}")
