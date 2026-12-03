# exploratory: newTerms, smoothNet, and newTerms - smoothNet at rows 6+12k
import math, numpy as np, mpmath
mpmath.mp.dps = 40
PI = [int(l) for l in open('/Users/juliansambrano/GitHub/Primebeat_081426/units/0596-edge-diagonal/run/pi_2pow.txt') if l.strip()]
def primes_upto(m):
    s = np.ones(m+1, bool); s[:2] = False
    for i in range(2, int(m**0.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
def Li(x):  # Stage3.Li = x/log x + int_2^x dt/log^2 t = li(x) - li(2) + 2/log 2
    x = mpmath.mpf(x); return mpmath.li(x) - mpmath.li(2) + 2/mpmath.log(2)
pat = mpmath.mpf(-13)/35   # netRounding(2^6) = -0.371429 (share.py, brute force)
for k in range(1, 5):
    n = 6 + 12*k; N = 2**n; h = n//2
    ps = primes_upto(2**h).astype(np.float64)
    prodP = mpmath.e**mpmath.mpf(math.fsum(np.log1p(-1.0/ps).tolist()))
    net = N*prodP - (PI[n] - PI[h] + 1)
    smooth = N*prodP - 1 - Li(N) + Li(2**h)
    new = net - pat
    d = new - smooth
    print(f"row {n}: newTerms={float(new):.4e}  smoothNet={float(smooth):.4e}  newTerms-smoothNet={float(d):.4f}  /sqrtN={float(d/mpmath.sqrt(N)):.4f}")
