# Exact shortest vector for the Gelfond-Schnirelman lattice, degree <= n in each of m variables.
# A = D * Gram, D = lcm(1..2n+1)^m, Gram_IJ = prod 1/(a_i+b_i+1): A is an integer matrix.
# min over nonzero integer P of int_{[0,1]^m} P^2 = lambda1(A)/D (lambda1 = least value of the form, an integer >= 1).
# Per-variable exponent e(m,n) = -log(lambda1/D)/m. Products give e(m,n) = e(1,n) exactly; e(m,n) > e(1,n) means
# a non-product polynomial beats every product.
import sys, json, math, itertools, time
from fractions import Fraction
from fpylll import IntegerMatrix, GSO, LLL, FPLLL, Enumeration
FPLLL.set_precision(400)
def lcm_upto(k):
    l = 1
    for i in range(2, k + 1): l = l * i // math.gcd(l, i)
    return l
def psi(x):
    s = 0.0
    for p in range(2, x + 1):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            pk = p
            while pk <= x: s += math.log(p); pk *= p
    return s
def solve(m, n):
    idx = list(itertools.product(range(n + 1), repeat=m)); N = len(idx)
    D = lcm_upto(2 * n + 1) ** m
    A = [[D // math.prod(a + b + 1 for a, b in zip(I, J)) for J in idx] for I in idx]
    M = GSO.Mat(IntegerMatrix.from_matrix(A), gram=True, float_type="mpfr")
    M.update_gso()
    LLL.Reduction(M)()
    U = M.U if M.U.nrows else None
    r0 = M.get_r(0, 0)
    enum = Enumeration(M)
    sols = enum.enumerate(0, N, r0 * 1.0000001, 0)
    dist, coeffs = sols[0]
    return D, N, dist, r0
out = {}
cases = [(1, n) for n in range(1, 13)] + [(2, n) for n in range(1, 7)] + [(3, n) for n in range(1, 4)] + [(4, 1), (4, 2)]
for m, n in cases:
    t = time.time()
    D, N, lam, r0 = solve(m, n)
    lam = round(lam)
    e = -math.log(lam / D) / m
    ps = psi(2 * n + 1)
    out[f"m{m}_n{n}"] = {"m": m, "n": n, "dim": N, "lambda1": lam, "log_D_over_m": round(math.log(D) / m, 6),
                         "per_variable_exponent": round(e, 6), "psi_2n_plus_1": round(ps, 6), "share_of_psi": round(e / ps, 6),
                         "lll_first": round(float(r0)), "secs": round(time.time() - t, 2)}
    print(json.dumps(out[f"m{m}_n{n}"]), flush=True)
json.dump(out, open(sys.argv[1], "w"), indent=1)
