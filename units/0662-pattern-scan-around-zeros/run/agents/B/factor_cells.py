# Stage 1: build the table, factor every prime cell, composite cell and a random
# same-bit-length baseline; cache to factors.json. Exploratory.
import json, math, random, sys, time

OUT = "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/B/"
DATA = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
TLIM = float(sys.argv[1]) if len(sys.argv) > 1 else 4.0

def small_primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
SP = small_primes(20000)
MRB = SP[:20]

def is_prime(n):
    if n < 2: return False
    for p in SP[:60]:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in MRB:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def brent(n, deadline):
    if n % 2 == 0: return 2
    rng = random.Random(n)
    while True:
        if time.time() > deadline: return None
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 256
        g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n); k += m
            r *= 2
            if time.time() > deadline: return None
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n; g = math.gcd(abs(x - ys), n)
        if g != n: return g

def factor(n, tlim=TLIM):
    """returns (dict prime->exp, complete_flag) for |n|>=1"""
    n = abs(n); f = {}
    for p in SP:
        if p * p > n: break
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
    if n == 1: return f, True
    deadline = time.time() + tlim
    stack, ok = [n], True
    while stack:
        m = stack.pop()
        if m == 1: continue
        if is_prime(m): f[m] = f.get(m, 0) + 1; continue
        d = brent(m, deadline)
        if d is None: ok = False; f[("U", m)] = 1; continue
        stack += [d, m // d]
    return f, ok

pi = [int(l) for l in open(DATA).read().split()]
assert len(pi) == 93
R = 92
N = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
T = {}
for r in range(R + 1): T[(r, 0)] = N[r]
for d in range(R):
    for r in range(d + 1, R + 1):
        T[(r, d + 1)] = T[(r, d)] - T[(r - 1, d)]
cells = [(r, d) for r in range(2, R + 1) for d in range(1, r)]
C = {k: 2 ** (k[0] - 1 - k[1]) - T[k] for k in cells}

def enc(f):
    return [[str(p) if isinstance(p, int) else "U" + str(p[1]), e] for p, e in f.items()]

rng = random.Random(20261129)
res = {"N": N, "cells": {}, "comp": {}, "rand": {}}
t0 = time.time(); skipped = {"cells": 0, "comp": 0, "rand": 0}
for k in cells:
    key = f"{k[0]},{k[1]}"
    for name, v in (("cells", T[k]), ("comp", C[k])):
        if v == 0: res[name][key] = [str(v), None, True]; continue
        f, ok = factor(v)
        if not ok: skipped[name] += 1
        res[name][key] = [str(v), enc(f), ok]
    v = T[k]
    if v != 0:
        b = abs(v).bit_length()
        x = rng.randrange(1 << (b - 1), 1 << b) if b > 1 else 1
        f, ok = factor(x)
        if not ok: skipped["rand"] += 1
        res["rand"][key] = [str(x), enc(f), ok]
res["skipped"] = skipped; res["tlim"] = TLIM; res["secs"] = time.time() - t0
json.dump(res, open(OUT + "factors.json", "w"))
print("cells", len(cells), "skipped", skipped, "secs %.1f" % res["secs"])
