#!/usr/bin/env python3
"""Exploratory pattern scan of the twisted pi(2^m) table. Patterns 1-3 only.
Pure python. Output: out.txt next to this script."""
import os, sys, math, random
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
OUT = open(os.path.join(HERE, "out.txt"), "w")
def p(*a):
    print(*a, file=OUT)

# ---------- data ----------
pi = [int(l.strip()) for l in open(DATA) if l.strip()]
assert len(pi) == 93
R = 92
N = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
T = {}
for r in range(0, R + 1):
    T[(r, 0)] = N[r]
for d in range(0, R):
    for r in range(d + 1, R + 1):
        T[(r, d + 1)] = T[(r, d)] - T[(r - 1, d)]
cells = [(r, d) for d in range(1, R) for r in range(d + 1, R + 1)]
P = {c: T[c] for c in cells}
C = {(r, d): 2 ** (r - 1 - d) - T[(r, d)] for (r, d) in cells}
zeros = [c for c in cells if P[c] == 0]
p("cells:", len(cells), "zero prime cells:", zeros)
p("check window (20,6) d4..8 rows 18..22:")
for d in range(4, 9):
    p("  d%d:" % d, [P[(r, d)] for r in range(18, 23)])
p("composite zeros:", [c for c in cells if C[c] == 0])

# ---------- number theory ----------
def iroot(n, k):
    if n < 2: return n
    x = int(round(n ** (1.0 / k)))
    for y in (x - 1, x, x + 1, x + 2):
        if y >= 0 and y ** k == n: return y
    # fallback newton
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n: lo = mid
        else: hi = mid - 1
    return lo

def iroot_floor(n, k):
    if n < 1: return 0
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n: lo = mid
        else: hi = mid - 1
    return lo

def perfect_power(n):
    """n>=2: return list of (a,k) with a^k=n, k>=2, a minimal-base representation first."""
    if n < 4: return []
    reps = []
    for k in range(2, n.bit_length() + 1):
        a = iroot_floor(n, k)
        if a >= 2 and a ** k == n:
            reps.append((a, k))
    return reps

def is_pp(n):
    return n >= 4 and bool(perfect_power(n))

def mr(n):
    if n < 2: return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    for q in small:
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:  # deterministic for n < 3.3e24; beyond: probabilistic with these + extra
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    if n >= 3317044064679887385961981:
        rnd = random.Random(n)
        for _ in range(20):
            a = rnd.randrange(2, n - 1)
            x = pow(a, d, n)
            if x in (1, n - 1): continue
            for _ in range(s - 1):
                x = x * x % n
                if x == n - 1: break
            else:
                return False
    return True

MU = {}
def mobius(k):
    if k in MU: return MU[k]
    n, res, q = k, 1, 2
    while q * q <= n:
        if n % q == 0:
            n //= q
            if n % q == 0: MU[k] = 0; return 0
            res = -res
        q += 1
    if n > 1: res = -res
    MU[k] = res; return res

def count_pp_le(n):
    """# perfect powers in [2, n] (a^k, a>=2, k>=2), distinct."""
    if n < 4: return 0
    tot = 0
    for k in range(2, n.bit_length() + 1):
        m = mobius(k)
        if m: tot -= m * (iroot_floor(n, k) - 1)
    return tot

def is_pow2(n): return n >= 1 and n & (n - 1) == 0
def is_mers(n): return n >= 1 and (n + 1) & n == 0          # 2^k - 1, k>=1
def is_fermat(n):
    if n < 3 or not is_pow2(n - 1): return False
    e = (n - 1).bit_length() - 1
    return e >= 1 and is_pow2(e) or e == 1  # 2^(2^j)+1 : e in {1,2,4,8,...}

SPECIAL = {
    "pow2": is_pow2,
    "fermat": is_fermat,
    "mersenne": is_mers,
    "perfpow": is_pp,
}

def count_special_le(name, n):
    if n < 1: return 0
    if name == "pow2": return n.bit_length()               # 1,2,4,...
    if name == "mersenne": return (n + 1).bit_length() - 1  # 1,3,7,...
    if name == "fermat":
        c, j = 0, 0
        while 2 ** (2 ** j) + 1 <= n: c += 1; j += 1
        return c
    if name == "perfpow": return count_pp_le(n)

def density(name, v):
    """density of the special set around v, over [v/2, 2v] (v>=4); small v: exact window [1, 2v+4]."""
    if v < 8:
        lo, hi = 1, 16
    else:
        lo, hi = v // 2, 2 * v
    return (count_special_le(name, hi) - count_special_le(name, lo - 1)) / (hi - lo + 1)

# ---------- pattern 1 + 2 per cell ----------
def dist_hits(v):
    """v = |value|. return {name: minimal distance in {0,1,2} or None}."""
    out = {}
    for nm, f in SPECIAL.items():
        best = None
        for j in (0, 1, 2):
            if (v - j >= 0 and f(v - j)) or f(v + j):
                best = j; break
        out[nm] = best
    return out

def describe(v):
    s = []
    reps = perfect_power(v) if v >= 4 else []
    if reps: s.append("=" + "=".join("%d^%d" % rk for rk in reps))
    for j in (1, 2):
        for sgn in (-1, 1):
            w = v + sgn * j
            if w < 1: continue
            tags = []
            if is_pow2(w): tags.append("2^%d" % (w.bit_length() - 1))
            if is_fermat(w): tags.append("Fermat" + ("(prime)" if mr(w) else "(composite)"))
            if is_mers(w):
                k = w.bit_length()
                tags.append("M%d%s" % (k, "(prime)" if mr(w) else ""))
            if is_pp(w) and not is_pow2(w):
                tags.append("pp:" + "=".join("%d^%d" % rk for rk in perfect_power(w)))
            if tags:
                s.append("%+d->%d[%s]" % (sgn * j, w, ",".join(tags)))
    return " ".join(s)

def band(r, d):
    g = r - d
    if g <= 3: return "g<=3"
    if g <= 10: return "g4-10"
    if g <= 30: return "g11-30"
    return "g>30"

def sizeclass(v):
    if v == 0: return "0"
    L = v.bit_length()
    if L <= 4: return "1-15"
    if L <= 8: return "16-255"
    if L <= 16: return "256-65535"
    if L <= 32: return "2^16-2^32"
    return ">2^32"

records = []
for kind, tab in (("P", P), ("C", C)):
    for c in cells:
        v = abs(tab[c])
        h = dist_hits(v) if v >= 1 else {nm: None for nm in SPECIAL}
        records.append(dict(kind=kind, cell=c, val=tab[c], v=v, h=h))

p("\n==== PATTERN 1: perfect powers (|value|>=4, a>=2,k>=2) ====")
for kind in ("P", "C"):
    recs = [x for x in records if x["kind"] == kind]
    pp = [x for x in recs if is_pp(x["v"])]
    p2 = [x for x in pp if is_pow2(x["v"])]
    expected = sum(density("perfpow", x["v"]) for x in recs if x["v"] >= 4)
    expected2 = sum(density("pow2", x["v"]) for x in recs if x["v"] >= 4)
    p("%s cells: %d; perfect powers: %d (of which powers of 2: %d); expected under size-matched density: pp %.2f, pow2 %.2f"
      % (kind, len(recs), len(pp), len(p2), expected, expected2))
    p("  by size class (hits / cells / expected):")
    for sc in ["1-15", "16-255", "256-65535", "2^16-2^32", ">2^32"]:
        rs = [x for x in recs if sizeclass(x["v"]) == sc]
        hh = [x for x in rs if is_pp(x["v"])]
        ex = sum(density("perfpow", x["v"]) for x in rs if x["v"] >= 4)
        p("    %-10s %4d / %5d / %.2f" % (sc, len(hh), len(rs), ex))
    p("  by band g=r-d (hits / cells / expected):")
    for b in ["g<=3", "g4-10", "g11-30", "g>30"]:
        rs = [x for x in recs if band(*x["cell"]) == b]
        hh = [x for x in rs if is_pp(x["v"])]
        ex = sum(density("perfpow", x["v"]) for x in rs if x["v"] >= 4)
        p("    %-7s %4d / %5d / %.2f" % (b, len(hh), len(rs), ex))
    p("  by depth (only depths with hits): d:hits/cells")
    byd = Counter(x["cell"][1] for x in pp)
    p("   ", " ".join("%d:%d/%d" % (d, byd[d], R - d) for d in sorted(byd)))
    p("  list (cell value =rep), excluding |v|<16 shown only as count:")
    small = [x for x in pp if x["v"] < 16]
    p("   |v|<16 hits:", len(small), " cells:", " ".join("(%d,%d)=%d" % (x["cell"] + (x["val"],)) for x in small))
    for x in sorted([x for x in pp if x["v"] >= 16], key=lambda x: (x["cell"][1], x["cell"][0])):
        p("   (%d,%d) %d %s" % (x["cell"] + (x["val"], describe(x["v"]))))

p("\n==== PATTERN 2: within 0/1/2 of special numbers (|value|>=1) ====")
p("special sets: pow2 = 2^k (k>=0); fermat = 2^(2^j)+1; mersenne = 2^k-1 (k>=1); perfpow = a^k (a>=2,k>=2)")
p("expected = sum over cells of (#positions at that distance) x (size-matched density of the set)")
for kind in ("P", "C"):
    recs = [x for x in records if x["kind"] == kind and x["v"] >= 1]
    p("%s cells with |v|>=1: %d" % (kind, len(recs)))
    for nm in SPECIAL:
        for j in (0, 1, 2):
            hits = [x for x in recs if x["h"][nm] == j]
            mult = 1 if j == 0 else 2
            ex = sum(mult * density(nm, x["v"]) for x in recs)
            hb = [x for x in hits if x["v"] >= 16]
            exb = sum(mult * density(nm, x["v"]) for x in recs if x["v"] >= 16)
            p("  %-8s dist=%d: hits %4d (exp %.2f) | restricted |v|>=16: hits %4d (exp %.2f)"
              % (nm, j, len(hits), ex, len(hb), exb))
    p("  list of %s cells with |v|>=16 at distance 1 or 2 from pow2/fermat/mersenne/perfpow, or equal to pow2/perfpow:" % kind)
    for x in sorted(recs, key=lambda x: (x["cell"][1], x["cell"][0])):
        if x["v"] < 16: continue
        if any(x["h"][nm] is not None for nm in SPECIAL):
            p("   (%d,%d) %d %s" % (x["cell"] + (x["val"], describe(x["v"]))))

p("\n==== PATTERN 3: binary structure ====")
def v2(n):
    if n == 0: return None
    return (n & -n).bit_length() - 1
def runs(n):
    s = bin(n)[2:]
    r1 = max((len(t) for t in s.split("0") if t), default=0)
    r0 = max((len(t) for t in s.split("1") if t), default=0)
    return r1, r0
def zpop(n):
    L = n.bit_length()
    if L < 2: return None
    return (bin(n).count("1") - 1 - (L - 1) / 2) / math.sqrt((L - 1) / 4)

for kind, tab in (("P", P), ("C", C)):
    vals = [(c, abs(tab[c])) for c in cells if tab[c] != 0]
    vd = Counter(min(v2(v), 12) for c, v in vals)
    n = len(vals)
    p("%s nonzero cells %d; 2-adic valuation distribution (observed / expected 2^-(k+1) x n):" % (kind, n))
    p("   " + " ".join("v2=%d:%d/%.0f" % (k, vd[k], n * 2 ** -(k + 1)) for k in range(0, 12)) + " v2>=12:%d/%.1f" % (vd[12], n * 2 ** -12))
    hi = sorted([(v2(v), c, tab[c]) for c, v in vals if v2(v) >= 8], key=lambda t: -t[0])
    p("   cells with v2>=8:", " ".join("(%d,%d)v2=%d" % (c + (k,)) for k, c, val in hi))
    # parity by band
    p("   odd fraction by band:", " ".join("%s:%.3f" % (b, sum(1 for c, v in vals if band(*c) == b and v % 2) / max(1, sum(1 for c, v in vals if band(*c) == b))) for b in ["g<=3", "g4-10", "g11-30", "g>30"]))
    zs = [zpop(v) for c, v in vals if v.bit_length() >= 8]
    p("   popcount z-score (|v|>=128, n=%d): mean %.3f sd %.3f" % (len(zs), sum(zs) / len(zs), math.sqrt(sum(z * z for z in zs) / len(zs) - (sum(zs) / len(zs)) ** 2)))
    ext = sorted([(zpop(v), c, v) for c, v in vals if v.bit_length() >= 8], key=lambda t: t[0])
    p("   lowest popcount z (|v|>=128):", " ".join("(%d,%d)z=%.2f pop=%d/L=%d" % (c + (z, bin(v).count('1'), v.bit_length())) for z, c, v in ext[:8]))
    p("   highest popcount z (|v|>=128):", " ".join("(%d,%d)z=%.2f pop=%d/L=%d" % (c + (z, bin(v).count('1'), v.bit_length())) for z, c, v in ext[-8:]))
    # longest runs relative to length: expected longest run ~ log2(L)
    rr = []
    for c, v in vals:
        L = v.bit_length()
        if L >= 8:
            r1, r0 = runs(v)
            rr.append((max(r1, r0) - math.log2(L), c, v, r1, r0))
    rr.sort(key=lambda t: -t[0])
    p("   longest-run excess over log2(L), top 10 (|v|>=128):", " ".join("(%d,%d)L=%d r1=%d r0=%d" % (c + (v.bit_length(), r1, r0)) for e, c, v, r1, r0 in rr[:10]))

# ---------- windows ----------
def flags(val):
    v = abs(val)
    f = ""
    if val == 0: return "ZERO"
    if is_pp(v): f += "P"          # perfect power
    if is_pow2(v): f += "2"
    h = dist_hits(v)
    for nm, ch in (("pow2", "b"), ("fermat", "f"), ("mersenne", "m"), ("perfpow", "q")):
        if h[nm] in (1, 2): f += ch + str(h[nm])
    return f or "."

def window(r0, d0, rr, dd):
    p("\n---- window around (%d,%d): rows %d-%d, depths %d-%d ----" % (r0, d0, rr[0], rr[-1], dd[0], dd[-1]))
    p("flags: P perfect power, 2 power of two, bN/fN/mN/qN = distance N (1 or 2) from pow2/Fermat/Mersenne/perfect power; '-' = cell out of range")
    for kind, tab in (("prime", P), ("composite", C)):
        p(" %s cells:" % kind)
        p("   d\\r " + " ".join("%14d" % r for r in rr))
        for d in dd:
            row = []
            for r in rr:
                if (r, d) in tab: row.append("%14s" % (str(tab[(r, d)])[:14]))
                else: row.append("%14s" % "-")
            p("   %2d  " % d + " ".join(row))
            row = []
            for r in rr:
                row.append("%14s" % (flags(tab[(r, d)]) if (r, d) in tab else "-"))
            p("       " + " ".join(row))
        p("   binary (v2, popcount/bitlen) of |value|:")
        for d in dd:
            row = []
            for r in rr:
                if (r, d) in tab and tab[(r, d)] != 0:
                    v = abs(tab[(r, d)])
                    row.append("%14s" % ("v%d %d/%d" % (v2(v), bin(v).count("1"), v.bit_length())))
                else:
                    row.append("%14s" % ("-" if (r, d) not in tab else "0"))
            p("   %2d  " % d + " ".join(row))
        # before / after counts
        for side, pred in (("before r<%d" % r0, lambda r: r < r0), ("after r>%d" % r0, lambda r: r > r0), ("same row", lambda r: r == r0)):
            cs = [(r, d) for d in dd for r in rr if (r, d) in tab and pred(r) and tab[(r, d)] != 0]
            npp = sum(1 for c in cs if is_pp(abs(tab[c])))
            nnear = sum(1 for c in cs if any(dist_hits(abs(tab[c]))[nm] in (0, 1, 2) for nm in ("pow2", "fermat", "mersenne")))
            nnearpp = sum(1 for c in cs if dist_hits(abs(tab[c]))["perfpow"] in (1, 2))
            expp = sum(density("perfpow", abs(tab[c])) for c in cs if abs(tab[c]) >= 4)
            exnear = sum(5 * density("pow2", abs(tab[c])) for c in cs)  # within +-2 of a power of 2: 5 positions (mersenne/fermat lie inside)
            p("   %-12s nonzero cells %2d: perfect powers %d (exp %.2f); within 2 of pow2/Fermat/Mersenne %d (exp~%.2f); within 1-2 of perfect power %d"
              % (side, len(cs), npp, expp, nnear, exnear, nnearpp))

window(20, 6, list(range(14, 27)), list(range(3, 10)))
window(8, 3, list(range(4, 15)), list(range(1, 7)))
window(4, 1, list(range(2, 11)), list(range(1, 5)))
window(2, 1, list(range(2, 9)), list(range(1, 4)))

# whole-table rate of the same window statistics for comparison, by band of the (20,6) window (g=r-d from 5 to 23)
p("\n---- whole-table comparison: all cells with 1<=d<=12 and 2<=g<=25 ----")
for kind, tab in (("prime", P), ("composite", C)):
    cs = [(r, d) for (r, d) in cells if d <= 12 and 2 <= r - d <= 25 and tab[(r, d)] != 0]
    npp = sum(1 for c in cs if is_pp(abs(tab[c])))
    expp = sum(density("perfpow", abs(tab[c])) for c in cs if abs(tab[c]) >= 4)
    nnear = sum(1 for c in cs if any(dist_hits(abs(tab[c]))[nm] in (0, 1, 2) for nm in ("pow2", "fermat", "mersenne")))
    exnear = sum(5 * density("pow2", abs(tab[c])) for c in cs)
    p("  %s: nonzero cells %d, perfect powers %d (exp %.2f), within 2 of pow2/Fermat/Mersenne %d (exp~%.2f)" % (kind, len(cs), npp, expp, nnear, exnear))

# Monte Carlo baseline for the (20,6) window: random integers with the same bit lengths
p("\n---- Monte Carlo: (20,6) window cells replaced by uniform random integers of the same bit length (10000 trials) ----")
rng = random.Random(12345)
for kind, tab in (("prime", P), ("composite", C)):
    cs = [(r, d) for d in range(3, 10) for r in range(14, 27) if (r, d) in tab and tab[(r, d)] != 0]
    Ls = [abs(tab[c]).bit_length() for c in cs]
    obs_pp = sum(1 for c in cs if is_pp(abs(tab[c])))
    obs_near = sum(1 for c in cs if any(dist_hits(abs(tab[c]))[nm] in (0, 1, 2) for nm in ("pow2", "fermat", "mersenne")))
    dist_pp, dist_near = Counter(), Counter()
    for _ in range(10000):
        a = b = 0
        for L in Ls:
            v = rng.randrange(1 << (L - 1), 1 << L) if L > 1 else 1
            if is_pp(v): a += 1
            if any(dist_hits(v)[nm] in (0, 1, 2) for nm in ("pow2", "fermat", "mersenne")): b += 1
        dist_pp[a] += 1; dist_near[b] += 1
    ge_pp = sum(n for k, n in dist_pp.items() if k >= obs_pp) / 10000
    ge_near = sum(n for k, n in dist_near.items() if k >= obs_near) / 10000
    p("  %s: %d cells; observed perfect powers %d, P(random >= obs) = %.4f; observed within-2 of pow2/F/M %d, P(random >= obs) = %.4f"
      % (kind, len(cs), obs_pp, ge_pp, obs_near, ge_near))
    p("     random pp count distribution:", dict(sorted(dist_pp.items())), " near:", dict(sorted(dist_near.items())))

p("\n---- Julian's four observations, checked ----")
for c, tab, lab in (((18, 6), P, "P"), ((19, 6), P, "P"), ((20, 6), C, "C"), ((20, 4), P, "P")):
    v = abs(tab[c])
    fac = []
    n, q = v, 2
    while q * q <= n:
        while n % q == 0: fac.append(q); n //= q
        q += 1
    if n > 1: fac.append(n)
    p("  %s%s = %d  factors %s  %s" % (lab, c, tab[c], fac, describe(v)))
OUT.close()
