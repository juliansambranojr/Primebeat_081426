# The one piece in psi form, on the real primes, x = 2^r.  psi(y) = sum of Lambda(q) over prime powers q <= y, r(y) = psi(y) - y.
# Exact (Chebyshev with the hyperbola cut at M = floor(sqrt x), Q = floor(x / M)):
#   log(x!) = sum_{m<=M} psi(x/m) + sum_{q<=Q} Lambda(q) floor(x/q) - M psi(Q)
# Parts, all from q <= x only:
#   W      = sum_{2<=m<=M} r(x/m) - x * int_Q^x r(u)/u^2 du        the sum over the points x/m minus its integral
#   Dsmall = sum_{q<=Q} Lambda(q) ({x/q} - 1/2)                     the sawtooth over the prime powers up to sqrt x
#   K      = -(1 + gamma) x - x * int_1^x r(u)/u^2 du               equals x * int_x^inf r(u)/u^2 du
# Derived by hand: r(x) - K = -W + Dsmall + r(Q)/2 + O(log x).  The script prints the left side minus the right side.
import sys, json, math
import numpy as np
RMAX = int(sys.argv[1]); X = 2 ** RMAX; G = 0.5772156649015329
sb = np.ones(X + 1, dtype=bool); sb[:2] = False
for i in range(2, math.isqrt(X) + 1):
    if sb[i]: sb[i * i::i] = False
P = np.nonzero(sb)[0]; del sb
qs = [P.astype(np.float64)]; ls = [np.log(P.astype(np.float64))]
k = 2
while 2 ** k <= X:
    pk = P[P <= int(round(X ** (1.0 / k))) + 1].astype(np.float64)
    v = pk ** k; keep = v <= X
    qs.append(v[keep]); ls.append(np.log(pk[keep])); k += 1
q = np.concatenate(qs); lam = np.concatenate(ls); o = np.argsort(q, kind="stable"); q = q[o]; lam = lam[o]
cpsi = np.concatenate([[0.0], np.cumsum(lam)]); cinv = np.concatenate([[0.0], np.cumsum(lam / q)])
def psi(y): return cpsi[np.searchsorted(q, y, side="right")]
def int_r(a, b):  # int_a^b (psi(u) - u)/u^2 du, exact for the step function psi
    ia, ib = np.searchsorted(q, a, side="right"), np.searchsorted(q, b, side="right")
    return cpsi[ia] * (1 / a - 1 / b) + (cinv[ib] - cinv[ia]) - (cpsi[ib] - cpsi[ia]) / b - math.log(b / a)
out = {}
for r in range(10, RMAX + 1):
    x = 2 ** r; M = math.isqrt(x); Q = x // M; sq = x ** 0.5
    m = np.arange(1, M + 1); ym = x / m
    iq = np.searchsorted(q, Q, side="right"); qq, ll = q[:iq], lam[:iq]
    fl = np.floor(x / qq)
    exact = float(psi(ym).sum() + (ll * fl).sum() - M * psi(Q)) - math.lgamma(x + 1)
    rx = float(psi(x) - x)
    W = float((psi(ym[1:]) - ym[1:]).sum()) - x * float(int_r(Q, x))
    Dsmall = float((ll * (x / qq - fl - 0.5)).sum())
    K = -(1 + G) * x - x * float(int_r(1.0, x))
    rQ = float(psi(Q) - Q)
    resid = (rx - K) - (-W + Dsmall + rQ / 2)
    out[r] = {"exact_identity_error": round(exact, 6), "r_x": round(rx / sq, 4), "K": round(K / sq, 4), "W": round(W / sq, 4),
              "Dsmall": round(Dsmall / sq, 4), "half_r_Q": round(rQ / 2 / sq, 4), "resid_abs": round(resid, 3), "log_x": round(math.log(x), 3),
              "sum_abs_terms": round(float(np.abs(psi(ym[1:]) - ym[1:]).sum()) / sq, 4)}
    print(r, json.dumps(out[r]), flush=True)
rs = sorted(out)
out["summary"] = {k2: max(abs(out[r][k2]) for r in rs) for k2 in ["exact_identity_error", "r_x", "K", "W", "Dsmall", "half_r_Q", "resid_abs"]}
print(json.dumps(out["summary"]))
json.dump(out, open(f"psi_piece_R{RMAX}.json", "w"), indent=1)
