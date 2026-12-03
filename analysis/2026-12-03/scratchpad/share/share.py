# exploratory: share of the repeating pattern in netRounding(2^(6+12k)), k = 0..4
import numpy as np, math, itertools
from fractions import Fraction
PI = [int(l) for l in open('/Users/juliansambrano/GitHub/Primebeat_081426/units/0596-edge-diagonal/run/pi_2pow.txt') if l.strip()]
def pi2(n): return PI[n]            # line n is pi(2^n)
def primes_upto(m):
    s = np.ones(m+1, bool); s[:2] = False
    for i in range(2, int(m**0.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
def net_brute(N):                  # definition: sum over subsets T of small primes
    ps = [int(p) for p in primes_upto(math.isqrt(N))]
    tot = Fraction(0)
    for r in range(len(ps)+1):
        for T in itertools.combinations(ps, r):
            q = math.prod(T); tot += (-1)**r * (Fraction(N, q) - N//q)
    return tot
def net_formula(n):                # N*prod(1-1/p) - (pi(N) - pi(sqrt N) + 1), N = 2^n, n even
    N = 2**n; ps = primes_upto(2**(n//2)).astype(np.float64)
    logP = math.fsum(np.log1p(-1.0/ps).tolist())
    return N*math.exp(logP) - (pi2(n) - pi2(n//2) + 1)
# check the formula against the definition at small rows
for n in (4, 6, 8, 10):
    print(f"check n={n}: brute={float(net_brute(2**n)):.6f} formula={net_formula(n):.6f}")
pat = float(net_brute(2**6))
print(f"pattern = netRounding(2^6) = {pat:.6f}")
for k in range(5):
    n = 6 + 12*k; tot = net_formula(n)
    print(f"row {n}: netRounding={tot:.6e}  newTerms={tot-pat:.6e}  pattern/total={pat/tot:.3e}")
