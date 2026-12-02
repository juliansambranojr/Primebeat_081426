# Weighted Gelfond-Schnirelman, weight x^k on [0,1]: min over nonzero integer P (deg <= n) of int x^k P^2.
# Gram G_ij = 1/(k+i+j+1); D = lcm(k+1..k+2n+1) clears it, so A = D*G is integer and min int = lambda1/D, lambda1 >= 1.
# log D splits into W (primes p in the window (k, k+2n+1], each log p once if p^2 > k+2n+1) and S (the rest).
# The loss is log lambda1: the inequality reads W >= log D - log lambda1 - S, so log lambda1 is what it gives away.
import sys, json, math
from fpylll import IntegerMatrix, GSO, LLL, FPLLL, Enumeration
FPLLL.set_precision(600)
def isprime(p): return p > 1 and all(p % q for q in range(2, int(p**0.5)+1))
def solve(k, n):
    lo, hi = k+1, k+2*n+1
    D = 1
    for i in range(lo, hi+1): D = D*i//math.gcd(D, i)
    A = [[D//(k+i+j+1) for j in range(n+1)] for i in range(n+1)]
    M = GSO.Mat(IntegerMatrix.from_matrix(A), gram=True, float_type="mpfr"); M.update_gso(); LLL.Reduction(M)()
    r0 = M.get_r(0, 0); lam = round(Enumeration(M).enumerate(0, n+1, r0*1.0000001, 0)[0][0])
    W = sum(math.log(p) for p in range(lo, hi+1) if isprime(p))
    logD = math.log(D)
    ep = {}
    for t in range(lo, hi+1):
        x, p = t, 2
        while p*p <= x:
            e = 0
            while x % p == 0: x //= p; e += 1
            if e: ep[p] = max(ep.get(p, 0), e)
            p += 1
        if x > 1: ep[x] = max(ep.get(x, 0), 1)
    assert abs(sum(e*math.log(p) for p, e in ep.items()) - logD) < 1e-6*logD
    W = sum(e*math.log(p) for p, e in ep.items() if p >= lo)
    Ssmall = sum(e*math.log(p) for p, e in ep.items() if p <= 2*n+1)
    return dict(k=k, n=n, logD=round(logD,4), W=round(W,4), S=round(logD-W,4), log_lambda1=round(math.log(lam),4),
                share=round((logD-math.log(lam))/logD,5), loss_over_W=round(math.log(lam)/W,5) if W else None,
                window_len=hi-lo+1, S_small_primes=round(Ssmall,4), S_other_scales=round(logD-W-Ssmall,4))
out=[]
for n in [24, 32, 40]:
    for c in [0, 0.125, 0.25, 0.5, 1, 2]:
        k = int(c*(2*n+1)); r = solve(k, n); out.append(r); print(json.dumps(r), flush=True)
json.dump(out, open(sys.argv[1], "w"), indent=1)
