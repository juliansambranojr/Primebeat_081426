# Weighted Gelfond-Schnirelman, weight x^k on [0, 1]: lambda = min over nonzero integer P of degree <= n of int x^k P^2.
# Gram G_ij = 1/(k+i+j+1); D = lcm(k+1..k+2n+1) clears it, so A = D*G is an integer matrix, min = lambda1/D, lambda1 >= 1.
# Exact: LLL in Gram mode, then enumeration (fpylll under Sage). log D splits into three disjoint parts by prime p:
#   W      p in the window (k, k+2n+1]   (primes of the window, the part a table row would be made of)
#   small  p <= 2n+1 and p <= k
#   other  2n+1 < p <= k                  (primes of smaller scales that divide a number of the window)
# The inequality reads W >= log D - log lambda1 - small - other: log lambda1 is the loss.
# RH strength would need the loss below a constant times sqrt(W); the prime number theorem, loss/W -> 0.
import sys, json, math
from fpylll import IntegerMatrix, GSO, LLL, FPLLL, Enumeration
FPLLL.set_precision(600)
def solve(k, n):
    lo, hi = k + 1, k + 2 * n + 1
    D = 1
    for t in range(lo, hi + 1): D = D * t // math.gcd(D, t)
    A = [[D // (k + i + j + 1) for j in range(n + 1)] for i in range(n + 1)]
    M = GSO.Mat(IntegerMatrix.from_matrix(A), gram=True, float_type="mpfr"); M.update_gso(); LLL.Reduction(M)()
    r0 = M.get_r(0, 0); lam = round(Enumeration(M).enumerate(0, n + 1, r0 * 1.0000001, 0)[0][0])
    ep = {}
    for t in range(lo, hi + 1):
        x, p = t, 2
        while p * p <= x:
            e = 0
            while x % p == 0: x //= p; e += 1
            if e: ep[p] = max(ep.get(p, 0), e)
            p += 1
        if x > 1: ep[x] = max(ep.get(x, 0), 1)
    logD = math.log(D)
    assert abs(sum(e * math.log(p) for p, e in ep.items()) - logD) < 1e-9 * logD
    W = sum(e * math.log(p) for p, e in ep.items() if p >= lo)
    small = sum(e * math.log(p) for p, e in ep.items() if p < lo and p <= 2 * n + 1)
    other = sum(e * math.log(p) for p, e in ep.items() if 2 * n + 1 < p < lo)
    loss = math.log(lam)
    return {"k": k, "n": n, "lambda1": lam, "log_D": round(logD, 4), "W": round(W, 4), "small": round(small, 4),
            "other": round(other, 4), "loss": round(loss, 4), "loss_over_W": round(loss / W, 5),
            "loss_over_sqrt_W": round(loss / math.sqrt(W), 4), "share_of_log_D": round((logD - loss) / logD, 5)}
out = {}
for n in [4, 8, 12, 16, 20, 24, 32, 40]:
    for c in [0, 0.125, 0.25, 0.5, 1, 2, 4, 8]:
        if n >= 24 and c > 2: continue
        k = int(c * (2 * n + 1)); key = f"n{n}_k{k}"
        if key in out: continue
        out[key] = solve(k, n); print(json.dumps(out[key]), flush=True)
k0 = {n: out[f"n{n}_k0"] for n in [4, 8, 12, 16, 20, 24, 32, 40]}
out["unweighted_loss_over_sqrt_W_n4"] = k0[4]["loss_over_sqrt_W"]
out["unweighted_loss_over_sqrt_W_n40"] = k0[40]["loss_over_sqrt_W"]
best = {n: min((v for kk, v in out.items() if isinstance(v, dict) and v["n"] == n), key=lambda v: v["loss_over_W"]) for n in k0}
out["best_k_per_n"] = {f"n{n}": best[n]["k"] for n in best}
out["best_loss_over_W_per_n"] = {f"n{n}": best[n]["loss_over_W"] for n in best}
json.dump(out, open(sys.argv[1], "w"), indent=1)
