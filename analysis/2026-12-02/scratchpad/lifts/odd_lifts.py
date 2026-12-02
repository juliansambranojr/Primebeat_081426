# Alpoge's move with table parts. For odd t <= T, Chebyshev's identity at N_t = t*2^r:
#   sum_{k<=N_t} (psi(N_t/k) - N_t/k) = log N_t! - N_t*H(N_t)   (SelfBound.self_bound_resid, prime-free right side).
# Its k = t term is psi(2^r) - 2^r, row r's residual. Summed over the lam odd t, row r appears lam times.
# rest = everything else; the move needs rest/lam to stay near the size of row r's residual as lam grows.
import sys, json, math
import numpy as np
MAXN = 1 << 24
s = np.ones(MAXN + 1, dtype=bool); s[:2] = False
for i in range(2, int(MAXN ** 0.5) + 1):
    if s[i]: s[i*i::i] = False
lam_n = np.zeros(MAXN + 1)
for p in np.flatnonzero(s):
    q = int(p); lp = math.log(q)
    while q <= MAXN: lam_n[q] += lp; q *= p
psi = np.cumsum(lam_n)
def Rpsi(y): return psi[int(y)] - y
out = {}
for r in (10, 11, 12):
    h = 2 ** (r / 2); rowres = Rpsi(2 ** r); res = {}
    for T in (1, 3, 7, 15, 31, 63, 127):
        if T * 2 ** r > MAXN: break
        ts = list(range(1, T + 1, 2)); lam = len(ts); rest = 0.0; far = 0.0
        for t in ts:
            N = t * 2 ** r
            k = np.arange(1, N + 1); y = N // k
            terms = psi[y] - N / k
            tot = terms.sum()
            rest += tot - (psi[2 ** r] - 2 ** r)
            far += sum(psi[N // kk] - N / kk for kk in range(1, t))      # scales above 2^r
        res[str(T)] = {"lam": lam, "rest_over_lam_h": round(rest / lam / h, 3), "far_over_lam_h": round(far / lam / h, 3)}
    out[str(r)] = {"row_residual_over_h": round(rowres / h, 4), "by_T": res}
    print(r, out[str(r)])
json.dump(out, open(sys.argv[1], "w"), indent=1)
