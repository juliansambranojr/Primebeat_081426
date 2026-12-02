"""EXPLORATORY. Legendre as a second evaluation: phi(x, primes <= sqrt x) = pi(x) - pi(sqrt x) + 1 exactly
(Legendre.primeCounting_eq_phi). Its main amount x * prod_{p <= sqrt x}(1 - 1/p) against phi itself, x = 2^r.
Prints the ratio main/phi and the fractional-part term (main - phi) / 2^(r/2)."""
import sys, numpy as np, math
pi = [int(v) for v in open(sys.argv[1])]
X = 2**21; s = np.ones(X+1, bool); s[:2] = False
for p in range(2, int(X**0.5)+1):
    if s[p]: s[p*p::p] = False
P = np.nonzero(s)[0]
for r in range(16, 43, 4):
    x = 2**r; q = math.isqrt(x)
    main = x * math.exp(np.sum(np.log1p(-1.0/P[P <= q])))
    phi = pi[r] - int(np.count_nonzero(P <= q)) + 1
    print("r = %d: main/phi = %.4f, (main - phi)/2^(r/2) = %.1f" % (r, main/phi, (main-phi)/2**(r/2)))
