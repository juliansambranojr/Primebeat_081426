# The two tests on the logged patterns (units 0661, 0662, 0664).
# Test 1, every row: the pattern's value in three bands of rows, 2-31, 32-61, 62-92.
# Test 2, only primes: the same statistic on 200 tables built the same way from random-prime rows
# (Cramer: each row count drawn with mean li(2^m) - li(2^(m-1)) and Poisson spread) and on the smooth li table.
import sys, json, math
import numpy as np
from mpmath import mp, li, mpf
mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]
R = len(pi) - 1
real = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
mean = [0, 1] + [li(mpf(2) ** m) - li(mpf(2) ** (m - 1)) for m in range(2, R + 1)]
smooth = [0, 1] + [int(mp.nint(mean[m])) for m in range(2, R + 1)]
rng = np.random.default_rng(1)
def cramer():
    rows = [0, 1]
    for m in range(2, R + 1):
        mu = mean[m]
        if mu < 1e15: rows.append(int(rng.poisson(float(mu))))
        else: rows.append(int(mp.nint(mu + mp.sqrt(mu) * rng.standard_normal())))
    return rows
def table(N):
    T = {(r, 0): N[r] for r in range(0, R + 1)}
    for d in range(1, R + 1):
        T[(d - 1, d - 1)] = T.get((d - 1, d - 1), 0)
        for r in range(0, R + 1):
            a = T.get((r, d - 1), 0); b = T.get((r - 1, d - 1), 0) if r >= 1 else 0
            T[(r, d)] = a - b
    return T
cells = [(r, d) for r in range(2, R + 1) for d in range(1, r)]
bands = {"2_31": (2, 31), "32_61": (32, 61), "62_92": (62, 92)}
def is_pp(v):
    v = abs(v)
    if v < 4 or v.bit_length() > 48: return False
    for k in range(2, v.bit_length() + 1):
        a = round(v ** (1 / k))
        for b in (a - 1, a, a + 1):
            if b >= 2 and b ** k == v: return True
    return False
def stats(N):
    T = table(N); s = {}
    s["zeros"] = [f"{r}_{d}" for r, d in cells if T[(r, d)] == 0]
    s["n_zeros"] = len(s["zeros"])
    small = [c for c in cells if 4 <= abs(T[c]) < 2 ** 48]
    s["pp_share_small"] = sum(is_pp(T[c]) for c in small) / max(1, len(small))
    for name, (a, b) in bands.items():
        cs = [(r, d) for r, d in cells if a <= r <= b]
        for p in (5, 7, 11):
            s[f"mod{p}_{name}"] = sum(T[c] % p == 0 for c in cs) / len(cs)
        pairs = [((r, d), (r, d + 1)) for r, d in cs if d + 1 < r and T[(r, d)] and T[(r, d + 1)]]
        s[f"gcd_{name}"] = sum(math.gcd(T[x], T[y]) > 1 for x, y in pairs) / len(pairs)
        d6 = [r for r in range(max(a, 7), b + 1) if T[(r, 6)] != 0]
        s[f"d6div7_{name}"] = sum(T[(r, 6)] % 7 == 0 for r in d6) / len(d6)
    return s
out = {"real": stats(real), "smooth": stats(smooth)}
ctrl = [stats(cramer()) for _ in range(200)]
keys = [k for k in out["real"] if k not in ("zeros",)]
out["cramer"] = {}
for k in keys:
    v = np.array([c[k] for c in ctrl], dtype=float); x = float(out["real"][k])
    out["cramer"][k] = {"mean": round(float(v.mean()), 4), "sd": round(float(v.std()), 4),
                        "share_below_real": round(float((v < x).mean()), 3), "share_equal_real": round(float((v == x).mean()), 3)}
nz = [c["n_zeros"] for c in ctrl]
out["cramer_zeros"] = {"tables_with_zero": sum(n > 0 for n in nz), "mean_zeros": round(float(np.mean(nz)), 2),
                       "max_row_of_a_zero": max([int(z.split("_")[0]) for c in ctrl for z in c["zeros"]] or [0]),
                       "zeros_past_row_25": sum(int(z.split("_")[0]) > 25 for c in ctrl for z in c["zeros"]),
                       "all_zero_rows": sorted({int(z.split("_")[0]) for c in ctrl for z in c["zeros"]})}
for k in ("real", "smooth"):
    out[k] = {kk: (round(v, 4) if isinstance(v, float) else v) for kk, v in out[k].items()}
json.dump(out, open(sys.argv[2], "w"), indent=1)
print(json.dumps({"real": out["real"], "smooth": out["smooth"], "cramer_zeros": out["cramer_zeros"]}, indent=0))
for k in keys: print(k, out["real"][k], out["cramer"][k])
