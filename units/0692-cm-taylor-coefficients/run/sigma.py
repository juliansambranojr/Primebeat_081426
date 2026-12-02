# The Weierstrass sigma function of the lemniscate (g2 = 4, g3 = 0, K = Q(i)): size of its Taylor coefficients
# against their divisibility at the inert primes p = 3 mod 4.
#   sigma(z) = z * exp(-sum_n c_{2n} z^(4n) / (4n (4n-1))) = sum_j s_j z^(4j+1) / (4j+1)!
# with c_k the Laurent coefficients of wp (as in hurwitz.py). a = 4j + 1 is the order of the derivative.
import sys, json, math
from fractions import Fraction
N = int(sys.argv[1])
c = {2: Fraction(1, 5), 3: Fraction(0)}
for k in range(4, 2 * N + 1):
    c[k] = Fraction(3, (2 * k + 1) * (k - 3)) * sum(c[m] * c[k - m] for m in range(2, k - 1))
l = [Fraction(0)] + [-c[2 * n] / (4 * n * (4 * n - 1)) for n in range(1, N + 1)]
e = [Fraction(1)]
for k in range(1, N + 1):
    e.append(sum(i * l[i] * e[k - i] for i in range(1, k + 1)) / k)
def vp(n, p):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
def primes_to(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
out = {}; nonint = 0; zeros = 0
for j in range(1, N + 1):
    a = 4 * j + 1
    s = e[j] * math.factorial(a)
    if s.denominator != 1: nonint += 1
    if s == 0: zeros += 1; continue
    num = abs(s.numerator)
    inert = [p for p in primes_to(a + 4) if p % 4 == 3]
    div = sum(vp(num, p) * math.log(p) for p in inert)
    pred = sum(sum(a // p ** ee for ee in range(1, 60, 2) if p ** ee <= a) * math.log(p) for p in inert)
    lognum = math.log(num)
    out[j] = {"a": a, "den": s.denominator, "log_size": round(lognum, 3), "div_inert": round(div, 3), "pred_inert": round(pred, 3),
              "half_log_fact": round(math.lgamma(a + 1) / 2, 3), "size_minus_div": round(lognum - div, 3), "size_minus_div_over_a": round((lognum - div) / a, 4),
              "size_minus_div_over_sqrt_a": round((lognum - div) / a ** 0.5, 3), "v3": vp(num, 3), "v7": vp(num, 7), "v11": vp(num, 11), "v19": vp(num, 19)}
    if j in (1, 2, 3, 5, 10, 20, 30, 40, 60, 80, 100, 120, 150) or j == N: print(j, json.dumps(out[j]), flush=True)
print(json.dumps({"non_integer": nonint, "zero": zeros}))
json.dump(out, open(f"sigma_N{N}.json", "w"), indent=1)
