"""EXPLORATORY. Row residual of the dyadic table from below, a = 1:
R_r = (pi(2^r) - pi(2^(r-1))) - (Li(2^r) - Li(2^(r-1))), Li' = 1/log (Stage3.Li's differences).
Prints min_r R_r / 2^(r/2) and, per theta, C(theta) = max_{r >= r0} (-R_r) / 2^(r*theta)."""
import sys, mpmath
mpmath.mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]
li = lambda x: mpmath.li(x)
R = {r: (pi[r]-pi[r-1]) - (li(mpmath.mpf(2)**r) - li(mpmath.mpf(2)**(r-1))) for r in range(2, len(pi))}
z = {r: float(R[r] / mpmath.mpf(2)**(mpmath.mpf(r)/2)) for r in R}
neg = [r for r in R if R[r] < 0]
print("rows", min(R), "..", max(R), "negative rows:", len(neg), "of", len(R))
print("min R_r/2^(r/2) = %.4f at r = %d; max = %.4f at r = %d" % (min(z.values()), min(z, key=z.get), max(z.values()), max(z, key=z.get)))
print("last 8 rows, R_r/2^(r/2):", ", ".join("%d:%.3f" % (r, z[r]) for r in sorted(R)[-8:]))
for r0 in (10, 40):
    for th in (0.5, 0.55, 0.6, 0.75):
        C = max(float(-R[r] / mpmath.mpf(2)**(r*th)) for r in R if r >= r0)
        print("r0 = %d, theta = %.2f: C = %.4f" % (r0, th, C))
