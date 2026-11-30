# Chebyshev's binomial bound on row 0 of the table: every prime in (2^m, 2^(m+1)] divides
# C(2^(m+1), 2^m) < 2^(2^(m+1)), and each such prime exceeds 2^m, so A036378(m) * m < 2^(m+1).
import sys
pi = [int(x) for x in open(sys.argv[1]).read().split()]
a = [pi[m+1] - pi[m] for m in range(len(pi) - 1)]
fails = [m for m in range(1, len(a)) if not a[m] * m < 2 ** (m + 1)]
print("rows checked", len(a) - 1, "fails", fails)
for m in (10, 20, 40, 91):
    print(m, a[m], 2 ** (m + 1) // m, round(a[m] * m / 2 ** (m + 1), 4))
