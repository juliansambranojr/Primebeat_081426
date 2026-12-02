"""EXPLORATORY. B7.3b sizing: differencing as the iterated map. The residual of cell (r, d) is
E(r, d) = sum_k (-1)^k C(d, k) R_{r-k} (tableFrom_eq_stencil on the residuals); row r enters with weight 1.
Prints, over r = 50..91, the rms of E(r, d) / 2^(r/2) per depth d and its growth factor per depth."""
import sys, math, mpmath
mpmath.mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]; two = mpmath.mpf(2)
R = {r: float((pi[r]-pi[r-1]) - (mpmath.li(two**r) - mpmath.li(two**(r-1)))) for r in range(2, len(pi))}
prev = None
for d in range(0, 13, 2):
    v = [sum((-1)**k * math.comb(d, k) * R[r-k] for k in range(d+1)) / 2**(r/2) for r in range(50, max(R)+1)]
    rms = (sum(x*x for x in v)/len(v))**0.5
    g = "" if prev is None else ", per depth %.3f" % ((rms/prev)**0.5)
    print("d = %2d: rms E/2^(r/2) = %.4f%s" % (d, rms, g)); prev = rms
print("1 + 1/sqrt2 = %.3f, 1 + sqrt2 = %.3f" % (1 + 2**-0.5, 1 + 2**0.5))
