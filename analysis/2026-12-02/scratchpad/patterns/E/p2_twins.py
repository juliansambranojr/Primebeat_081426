import sys, math, time
sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/E")
from common import *
import numpy as np

M = int(sys.argv[1]) if len(sys.argv) > 1 else 32
LIM = 2 ** M
t0 = time.time()

# base primes up to sqrt(LIM+2)
B = math.isqrt(LIM + 2) + 1
bs = np.ones(B + 1, dtype=bool); bs[:2] = False
for i in range(2, math.isqrt(B) + 1):
    if bs[i]:
        bs[i * i::i] = False
base = np.nonzero(bs)[0].astype(np.int64)
base_odd = base[base > 2]

bounds = np.array([2 ** k for k in range(M + 1)], dtype=np.int64)
primes_row = np.zeros(M + 1, dtype=np.int64)
twins_row = np.zeros(M + 1, dtype=np.int64)  # pair (p,p+2) assigned to row of p, p+2 <= anything
SEG = 2 ** 26
lo = 0
while lo < LIM:
    hi = min(lo + SEG, LIM)           # count primes p in [lo, hi), twins with p in [lo,hi)
    top = hi + 2                       # sieve [lo, top]
    n = top - lo + 1
    s = np.ones(n, dtype=bool)
    if lo == 0:
        s[0:2] = False
    for p in base:
        p = int(p)
        if p * p > top:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        s[start - lo::p] = False
    core = s[: hi - lo]
    idx = np.nonzero(core)[0].astype(np.int64) + lo
    # p in [lo,hi): row = searchsorted(bounds, p, 'left')  (p in (2^(m-1),2^m] -> m)
    rr = np.searchsorted(bounds, idx, side="left")
    primes_row += np.bincount(rr, minlength=M + 1)[: M + 1]
    tw = core & s[2: hi - lo + 2]
    tidx = np.nonzero(tw)[0].astype(np.int64) + lo
    rt = np.searchsorted(bounds, tidx, side="left")
    twins_row += np.bincount(rt, minlength=M + 1)[: M + 1]
    lo = hi
# number 2^M itself (row M upper edge) is even -> not prime for M>=2; p=2^M not a twin start
elapsed = time.time() - t0
print(f"sieved to 2^{M} = {LIM} in {elapsed:.1f}s (numpy segmented sieve; numpy {np.__version__})")
# validate prime counts against pi_2pow.txt
ok = all(int(primes_row[m]) == N[m] for m in range(1, M + 1))
print("prime counts per row match pi_2pow.txt for rows 1..%d:" % M, ok)

# straddling: pair (2^m-1, 2^m+1)
strad = [m for m in range(1, 93) if is_prime(2 ** m - 1) and is_prime(2 ** m + 1)]
print("twin pairs straddling a row edge 2^m (p=2^m-1, p+2=2^m+1, both prime), m=1..92:", strad,
      "->", [(2 ** m - 1, 2 ** m + 1) for m in strad])
print("(a pair (p,p+2) with p odd can straddle 2^m only as (2^m-1,2^m+1); checked for all m<=92 with is_prime)")
# within-row convention
within = [int(twins_row[m]) - (1 if m in strad else 0) for m in range(M + 1)]

C2 = 0.6601618158468695739278121
def hl(a, b, n=4000):
    # integral a..b dt/ln^2 t with t=e^u: int e^u/u^2 du, Simpson
    ua, ub = math.log(a), math.log(b)
    h = (ub - ua) / n
    f = lambda u: math.exp(u) / (u * u)
    s = f(ua) + f(ub) + sum((4 if i % 2 else 2) * f(ua + i * h) for i in range(1, n))
    return 2 * C2 * s * h / 3

Tw = [0] + [int(twins_row[m]) for m in range(1, M + 1)]
print()
print("m | N(m) | twins(p in row m) | twins both in row | HL 2C2*int dt/ln^2t over (2^(m-1),2^m] | ratio | zeros reading row")
for m in range(1, M + 1):
    e = hl(2 ** (m - 1), 2 ** m) if m >= 2 else float("nan")
    print(f"{m} | {N[m]} | {Tw[m]} | {within[m]} | {e:.2f} | {Tw[m]/e if m>=2 else float('nan'):.4f} | {','.join(zero_reading(m))}")

for name, rows in (("p-row convention", Tw), ("both-in-row convention", [0] + within[1:])):
    T = table(rows)
    P = table(N[: M + 1])
    zs = [(r, d) for d in range(1, M + 1) for r in range(d + 1, M + 1) if T[r][d] == 0]
    print()
    print(f"twin table ({name}), rows 0..{M}: zero cells with 1<=d<r<={M}: {len(zs)} -> {zs}")
    agree = disagree = tz = pz = 0
    for d in range(1, M + 1):
        for r in range(d + 1, M + 1):
            a, b = P[r][d], T[r][d]
            if a == 0: pz += 1
            if b == 0: tz += 1
            if a and b:
                if (a > 0) == (b > 0): agree += 1
                else: disagree += 1
    print(f"  cells 1<=d<r<={M}: both nonzero same sign {agree}, opposite sign {disagree}, prime-table zeros {pz}, twin-table zeros {tz}")
    print("  twin cells at the four prime zeros and their 8 neighbours (value; prime value):")
    for (r, d) in ZEROS:
        line = []
        for dr in (-1, 0, 1):
            for dd in (-1, 0, 1):
                rr, d2 = r + dr, d + dd
                if 1 <= d2 < rr <= M:
                    line.append(f"({rr},{d2})={T[rr][d2]};{P[rr][d2]}")
        print("   ", (r, d), " ".join(line))
    # sign by depth: for each d, first r from which twin cells stay positive, same for prime
    print("  depth d: last r with twin cell <=0 ; last r with prime cell <=0  (r<=%d)" % M)
    for d in range(1, 11):
        lt = max([r for r in range(d + 1, M + 1) if T[r][d] <= 0], default=None)
        lp = max([r for r in range(d + 1, M + 1) if P[r][d] <= 0], default=None)
        nt = sum(1 for r in range(d + 1, M + 1) if T[r][d] < 0)
        npp = sum(1 for r in range(d + 1, M + 1) if P[r][d] < 0)
        print(f"   d={d}: twin last<=0 r={lt} (neg cells {nt}); prime last<=0 r={lp} (neg cells {npp})")
    # rows 14..20 twin column at depth 6
    print("  twin rows read by (20,6), rows 14..20:", rows[14:21] if M >= 20 else None)
