# The ramp weight of the main inequality, in Chebyshev's terms.
# Claim: sum over primes l of log l * max(floor(j/l) - k, 0)
#      = sum over primes l of log l * floor(j/l)  -  sum_{i=1..k} theta(j/i)
# and, with r(y) = theta(y) - y, what the left side is in units of sqrt(x), x = j/k.
import math
def primes(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\0\0'
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
for j, k in [(10**4, 10), (10**5, 100), (10**6, 100), (10**6, 1000), (4*10**6, 2000)]:
    P = primes(j); logs = [math.log(p) for p in P]
    ramp = sum(L*max(j//p - k, 0) for p, L in zip(P, logs))
    full = sum(L*(j//p) for p, L in zip(P, logs))
    cum = [0.0]*(j+2); t = 0.0; it = iter(zip(P, logs)); nxt = next(it)
    for n in range(1, j+1):
        if nxt and nxt[0] == n:
            t += nxt[1]; nxt = next(it, None)
        cum[n] = t
    far = sum(cum[j//i] for i in range(1, k+1))
    x = j/k
    resid_far = sum(cum[j//i] - j/i for i in range(1, k+1))
    print(f"j={j} k={k} x={x:.0f}  identity_err={ramp-(full-far):.3e}  "
          f"sum_far_resid/(k*sqrt(x))={resid_far/(k*math.sqrt(x)):+.4f}  "
          f"sum_abs_far_resid/(k*sqrt(x))={sum(abs(cum[j//i]-j/i) for i in range(1,k+1))/(k*math.sqrt(x)):.4f}")
