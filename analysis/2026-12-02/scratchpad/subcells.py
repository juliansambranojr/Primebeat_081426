"""EXPLORATORY. Lifts from sub-cells: row m split into ladders a_j = 1 + j 2^(-m/2), j < 2^(m/2).
c_j = cellResid(a_j, m, 0) = resid(a_j, m) - resid(a_j, m-1), resid(a, m) = pi(floor(a 2^m)) - Li(a 2^m).
Prints per m: min_j c_j / 2^(m/2) (one ladder from below) and mean_j c_j / 2^(m/2) (the average over the lifts)."""
import numpy as np, mpmath
mpmath.mp.dps = 20
M = 24; X = 2**(M+1) + 2
s = np.ones(X, dtype=bool); s[:2] = False
for p in range(2, int(X**0.5)+1):
    if s[p]: s[p*p::p] = False
pc = np.cumsum(s)
def resid(a, m):
    x = a * 2**m
    return int(pc[int(mpmath.floor(x))]) - mpmath.li(x)
for m in range(12, M+1, 2):
    J = 2**(m//2); c = []
    for j in range(J):
        a = 1 + mpmath.mpf(j) / J
        c.append(float((resid(a, m) - resid(a, m-1)) / mpmath.mpf(2)**(m/2)))
    c = np.array(c)
    print("m = %d: %d ladders, min %.4f, mean %.4f, sd %.4f, mean*sqrt(J)/sd %.2f" % (m, J, c.min(), c.mean(), c.std(), c.mean()*J**0.5/c.std()))
