# Size the composite split (CompositeSplit.composites_no_signs) as a second evaluation of a row.
# pi(N) = N - 1 - sum_{p <= sqrt N} (rough(N,p) - 1), rough(N,p) = #{n <= N : minFac n = p}.
# For p^3 > N, rough(N,p) = 1 + pi(N/p) - pi(p-1): the part is a prime count of a smaller scale.
# Residual R(y) = pi(y) - li(y). Large-p part residual e_p = R(N/p) - R(p-1) (smooth Li(N/p) - Li(p-1)).
import sys, json, math
import numpy as np
from scipy.special import expi
RMAX = int(sys.argv[1]); M = 1 << RMAX
s = np.ones(M + 1, dtype=bool); s[:2] = False
for i in range(2, int(M ** 0.5) + 1):
    if s[i]: s[i*i::i] = False
primes = np.flatnonzero(s)
def pi(y): return np.searchsorted(primes, np.floor(y), side="right")
def li(y): return expi(np.log(y))
def R(y): return pi(y) - (li(y) - 0.5 * li(np.sqrt(y)))
out = {}
for r in range(12, RMAX + 1):
    N = 1 << r; sq = math.isqrt(N)
    ps = primes[primes <= sq].astype(float)
    big = ps[ps ** 3 > N]
    e = R(N / big) - R(big - 1)
    RN = float(R(N)); h = N ** 0.5
    loss = float(np.sum((N / ps) ** 0.5) / h)          # triangle loss if each part's residual is ~ sqrt(its scale)
    out[r] = {"R_over_h": round(RN / h, 4), "parts": int(ps.size), "large_parts": int(big.size),
              "sum_abs_e_large_over_h": round(float(np.sum(np.abs(e)) / h), 3),
              "sum_e_large_over_h": round(float(np.sum(e) / h), 3),
              "loss_sum_p_neg_half": round(loss, 2), "loss_pred_2r4_over_r": round(2 ** (r / 4) / r * 4, 2)}
    print(r, out[r])
json.dump(out, open(sys.argv[2], "w"), indent=1)
