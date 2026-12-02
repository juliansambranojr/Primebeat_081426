import math
from math import comb

DATA = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
PI = [int(x) for x in open(DATA).read().split()]
assert len(PI) == 93
N = [0] + [PI[m] - PI[m - 1] for m in range(1, 93)]
ZEROS = [(2, 1), (4, 1), (8, 3), (20, 6)]


def table(rows):
    """T[r][d] for 0<=d<=r, backward differences along rows."""
    R = len(rows) - 1
    T = [[None] * (R + 1) for _ in range(R + 1)]
    for r in range(R + 1):
        T[r][0] = rows[r]
    for d in range(1, R + 1):
        for r in range(d, R + 1):
            T[r][d] = T[r][d - 1] - T[r - 1][d - 1]
    return T


def cell(rows, r, d):
    return sum((-1) ** k * comb(d, k) * rows[r - k] for k in range(d + 1))


SMALLP = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]


def mr(n, bases):
    if n < 2:
        return False
    for p in SMALLP:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def jacobi(a, n):
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def strong_lucas(n):
    D = 5
    while True:
        j = jacobi(D, n)
        if j == -1:
            break
        if j == 0 and abs(D) != n:
            return False
        D = -D - 2 if D > 0 else -D + 2
    if math.isqrt(n) ** 2 == n:
        return False
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # compute U_d, V_d via binary method
    U, V, Qk = 1, P, Q % n
    inv2 = (n + 1) // 2
    for bit in bin(d)[3:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == '1':
            U, V = (P * U + V) * inv2 % n, (D * U + P * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if V == 0:
            return True
    return False


FIRST13 = SMALLP[:13]
DET_LIMIT = 3317044064679887385961981  # first 13 prime bases deterministic below this


def is_prime(n):
    """Deterministic (first 13 prime bases) below DET_LIMIT; above it, BPSW
    (MR base 2 + strong Lucas) plus MR with 25 prime bases."""
    if n < DET_LIMIT:
        return mr(n, FIRST13)
    return mr(n, SMALLP) and strong_lucas(n)


def factor(n):
    if n == 0:
        return "0"
    s = "-" if n < 0 else ""
    n = abs(n)
    if n == 1:
        return s + "1"
    out = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append(f"{p}^{e}" if e > 1 else str(p))
        p += 1 if p == 2 else 2
        if p > 10**7:
            break
    if n > 1:
        out.append(str(n))
    return s + "*".join(out)


def zero_reading(m):
    """which zeros read row m (rows r-d..r)"""
    return [f"({r},{d})" for (r, d) in ZEROS if r - d <= m <= r]
