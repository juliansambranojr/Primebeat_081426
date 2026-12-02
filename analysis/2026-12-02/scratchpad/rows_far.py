"""EXPLORATORY. Alpoge's shape on the table: does a row's residual from below track a far row?
z_r = R_r / 2^(r/2), R_r the a = 1 row residual. For c = 2, 3: pairs (r, c*r) inside the table.
Prints the correlation of z_r with z_{cr} and K_c = max_r (-z_r - |z_{cr}|), the gain left over."""
import sys, mpmath
mpmath.mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]
two = mpmath.mpf(2)
R = {r: (pi[r]-pi[r-1]) - (mpmath.li(two**r) - mpmath.li(two**(r-1))) for r in range(2, len(pi))}
z = {r: float(R[r] / two**(mpmath.mpf(r)/2)) for r in R}
for c in (2, 3):
    P = [(z[r], z[c*r]) for r in range(10, max(R)//c + 1) if c*r in z]
    n = len(P); mx = sum(a for a,_ in P)/n; my = sum(b for _,b in P)/n
    cov = sum((a-mx)*(b-my) for a,b in P); va = sum((a-mx)**2 for a,_ in P); vb = sum((b-my)**2 for _,b in P)
    K = max(-a - abs(b) for a,b in P)
    print("c = %d: %d pairs from r = 10, corr(z_r, z_cr) = %.3f, K = max(-z_r - |z_cr|) = %.4f" % (c, n, cov/(va*vb)**0.5, K))
