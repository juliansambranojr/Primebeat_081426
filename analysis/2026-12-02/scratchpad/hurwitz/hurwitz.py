# Hurwitz numbers H_n (the lemniscate, K = Q(i)): size against divisibility at the inert primes p = 3 mod 4.
# wp(z) = z^-2 + sum_{k>=2} c_k z^(2k-2), wp'^2 = 4 wp^3 - 4 wp (g2 = 4, g3 = 0): c_2 = 1/5, c_3 = 0,
# c_k = 3/((2k+1)(k-3)) * sum_{m=2}^{k-2} c_m c_{k-m}.   H_n = c_{2n} * 4n * (4n-2)! / 2^(4n).
# The jet: D_n = (4n-2)! * c_{2n} = 2^(4n) H_n / (4n), the (4n-2)-th Taylor coefficient times its factorial.
import sys, json, math
from fractions import Fraction
N = int(sys.argv[1])
c = {2: Fraction(1, 5), 3: Fraction(0)}
for k in range(4, 2 * N + 1):
    c[k] = Fraction(3, (2 * k + 1) * (k - 3)) * sum(c[m] * c[k - m] for m in range(2, k - 1))
def vp(n, p):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
def primes_to(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
out = {}
for n in range(1, N + 1):
    a = 4 * n - 2
    D = c[2 * n] * math.factorial(a)
    num, den = abs(D.numerator), D.denominator
    PR = primes_to(max(4 * n + 2, 5))
    inert = [p for p in PR if p % 4 == 3]
    div = sum(vp(num, p) * math.log(p) for p in inert)                 # divisibility found at the inert primes
    pred = sum(sum(a // p ** e for e in range(1, 60, 2) if p ** e <= a) * math.log(p) for p in inert)  # sum over odd e of floor(a/p^e)
    lognum, logden = math.log(num), math.log(den)
    rest = lognum - div                                                 # the numerator's part at the other primes
    out[n] = {"a": a, "log_num": round(lognum, 3), "log_den": round(logden, 3), "div_inert": round(div, 3), "pred_inert": round(pred, 3),
              "log_fact": round(math.lgamma(a + 1), 3), "rest_over_a": round(rest / a, 4), "div_over_alog": round(div / (a * math.log(a)), 4),
              "v3": vp(num, 3), "v7": vp(num, 7), "v11": vp(num, 11)}
    if n in (1, 2, 3, 5, 10, 20, 40, 60, 80, 100, 120, 150, 200) or n == N: print(n, json.dumps(out[n]), flush=True)
json.dump(out, open(f"hurwitz_N{N}.json", "w"), indent=1)
