# Headline numbers of the five pattern agents' scan (run/agents/A..E, copied as produced).
# Recomputed here from the π list where cheap; the rest read from the agents' own output files.
import json, re
pi = [int(x) for x in open("pi_2pow.txt")]
R = len(pi) - 1
N = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
T = {(r, 0): N[r] for r in range(R + 1)}
for d in range(1, R + 1):
    for r in range(d, R + 1):
        T[(r, d)] = T[(r, d - 1)] - T[(r - 1, d - 1)]
cells = [(r, d) for r in range(2, R + 1) for d in range(1, r)]
out = {"rows_to": R, "cells": len(cells), "zeros": [f"{r}_{d}" for r, d in cells if T[(r, d)] == 0]}
out["frac_zero_mod"] = {str(p): round(sum(T[c] % p == 0 for c in cells) / len(cells), 4) for p in (5, 7, 11)}

def is_pp(v):
    v = abs(v)
    if v < 4: return False
    for k in range(2, v.bit_length() + 1):
        a = round(v ** (1 / k))
        for b in (a - 1, a, a + 1):
            if b >= 2 and b ** k == v: return True
    return False
win = [(r, d) for r in range(14, 27) for d in range(3, 10) if (r, d) != (20, 6)]
pp = [c for c in win if is_pp(T[c])]
out["window_20_6"] = {"cells": len(win), "perfect_powers": len(pp),
                      "pp_before": sum(r < 20 for r, d in pp), "pp_row20": sum(r == 20 for r, d in pp),
                      "pp_after": sum(r > 20 for r, d in pp),
                      "pp_cells": {f"{r}_{d}": T[(r, d)] for r, d in pp}}
d6 = [r for r in range(7, R + 1) if T[(r, 6)] != 0]
out["depth6_share_div7"] = round(sum(T[(r, 6)] % 7 == 0 for r in d6) / len(d6), 3)
out["cell_18_1"] = T[(18, 1)]
out["cell_19_4"] = T[(19, 4)]
out["composite_20_6"] = 2 ** 13 - T[(20, 6)]
out["rows_14_20"] = {str(m): N[m] for m in range(14, 21)}

def mr(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
out["fermat_edge_rows"] = [m for m in range(1, R + 1) if mr(2 ** (m - 1) + 1)]
out["mersenne_edge_rows"] = [m for m in range(1, R + 1) if mr(2 ** m - 1)]

def terms(r, d):
    from math import comb
    return [(-1) ** k * comb(d, k) * N[r - k] for k in range(d + 1)]
def sign_changes(ts):
    s, prev, n = 0, 0, 0
    for t in ts:
        s += t
        if s != 0:
            if prev and (s > 0) != (prev > 0): n += 1
            prev = s
    return n
t = terms(20, 6)
out["sum_20_6"] = {"positive": sum(x for x in t if x > 0), "negative": -sum(x for x in t if x < 0),
                   "sign_changes": sign_changes(t)}
base = [sign_changes(terms(r, 6)) for r in range(7, 61) if r != 20]
out["sum_depth6_baseline"] = {"cells": len(base), "changes_5": base.count(5), "changes_6": base.count(6)}

# Read from the agents' outputs (scripts in run/agents/, not re-run here).
A = open("agents/A/powers_out.txt").read()
out["agentA_pp_table"] = int(re.search(r"perfect powers: (\d+)", A).group(1))
out["agentA_pp_expected"] = float(re.search(r"pp ([\d.]+), pow2", A).group(1))
out["agentA_window_p"] = float(re.search(r"observed perfect powers \d+, P\(random >= obs\) = ([\d.]+)", A).group(1))
B = open("agents/B/analysis_out.txt").read()
blk = B[B.index("before: pairs 101"):]
out["agentB_gcd_before"] = float(re.search(r"before: pairs \d+ gcd>1 \d+ \(([\d.]+)\)", blk).group(1))
out["agentB_gcd_after"] = float(re.search(r"after : pairs \d+ gcd>1 \d+ \(([\d.]+)\)", blk).group(1))
D = open("agents/D/p1_out.txt").read()
out["agentD_nonforced_pairs"] = int(re.search(r"exact pairs \(nonzero values\): total (\d+)", D).group(1))
json.dump(out, open("summary.json", "w"), indent=1)
print(json.dumps(out))
