# The exact split of the integers up to x by largest prime factor, on the real primes, x = 2^r.
#   floor(x) = 1 + [pi(x) - pi(sqrt x)] + A(x) + B(x)
#   A(x) = sum_{2 <= m <= sqrt x} [pi(x/m) - pi(sqrt x)]   composites m*p with p > sqrt x (then m < p, one way each)
#   B(x) = Psi(x, sqrt x) - 1                              integers n >= 2 whose prime factors are all <= sqrt x
# B is computed independently (a sieve of log sums) up to r = RB; the identity is then checked as integers.
# Residuals: R(y) = pi(y) - li(y), and Rr(y) = pi(y) - Riemann's R(y) (Gram series).
import sys, json, math
import numpy as np
from scipy.special import expi, zeta
RMAX, RB = int(sys.argv[1]), int(sys.argv[2])
X = 2 ** RMAX
sb = np.ones(X + 1, dtype=bool); sb[:2] = False
for i in range(2, math.isqrt(X) + 1):
    if sb[i]: sb[i * i::i] = False
pi = np.cumsum(sb, dtype=np.int32)
def li(y): return expi(np.log(y))
K = np.arange(1, 160); logfact = np.cumsum(np.log(K)); zk = zeta(K + 1.0)
def riem(y):
    L = np.log(np.asarray(y, dtype=float))[..., None]
    return 1 + np.sum(np.exp(K * np.log(L) - logfact - np.log(K) - np.log(zk)), axis=-1)
out = {}
for r in range(10, RMAX + 1):
    x = 2 ** r; s = math.isqrt(x)
    m = np.arange(2, s + 1); y = x / m; yi = x // m
    A = int((pi[yi].astype(np.int64) - int(pi[s])).sum())
    Bid = x - 1 - (int(pi[x]) - int(pi[s])) - A
    row = {"x": x, "pi": int(pi[x]), "pi_sqrt": int(pi[s]), "A": A, "B_identity": Bid}
    if r <= RB:
        acc = np.zeros(x + 1, dtype=np.float64)
        for p in np.nonzero(sb[:s + 1])[0]:
            q = int(p)
            while q <= x:
                acc[q::q] += math.log(p); q *= int(p)
        n = np.arange(2, x + 1)
        B = int(np.count_nonzero(np.abs(acc[2:] - np.log(n)) < 1e-6)); del acc, n
        row.update(B_sieve=B, identity_exact=(B == Bid))
    sq = x ** 0.5
    Rm = pi[yi] - li(y); Rrm = pi[yi] - riem(y)
    row.update(R_x=round(float(pi[x] - li(x)) / sq, 4), Rr_x=round(float(pi[x] - riem(x)) / sq, 4),
               S_li=round(float(Rm.sum()) / sq, 4), S_li_over_x34=round(float(Rm.sum()) / x ** 0.75, 4),
               S_riem=round(float(Rrm.sum()) / sq, 4), S_riem_abs=round(float(np.abs(Rrm).sum()) / sq, 4),
               S_riem_abs_over_x34=round(float(np.abs(Rrm).sum()) / x ** 0.75, 4),
               sqrtterm_riem=round(s * float(pi[s] - riem(s)) / sq, 4), A_over_x=round(A / x, 5), B_over_x=round(Bid / x, 5))
    out[r] = row; print(r, json.dumps(row), flush=True)
rs = sorted(out)
out["summary"] = {"rows_checked_by_sieve": sum(1 for r in rs if out[r].get("identity_exact")), "rows_failed": sum(1 for r in rs if out[r].get("identity_exact") is False),
                  "max_abs_S_riem": max(abs(out[r]["S_riem"]) for r in rs), "max_abs_Rr_x": max(abs(out[r]["Rr_x"]) for r in rs),
                  "max_abs_sqrtterm_riem": max(abs(out[r]["sqrtterm_riem"]) for r in rs), "row_max_sqrtterm": max(rs, key=lambda r: abs(out[r]["sqrtterm_riem"])),
                  "row_max_S_riem": max(rs, key=lambda r: abs(out[r]["S_riem"]))}
print(json.dumps(out["summary"]))
json.dump(out, open(f"hyper_R{RMAX}.json", "w"), indent=1)
