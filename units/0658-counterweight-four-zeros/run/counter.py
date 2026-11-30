"""The prime cell and the composite cell at the four zeros and two cells beside them, and the
depth-6 cells of the start rows. P(r,d) = tableFrom rowN r d with backward differences
(analysis/2026-11-28/lean_rh/Stage3/TablePort/Construction.lean:49); the row N(m) = pi(2^m) -
pi(2^(m-1)) for m >= 1 and 0 for m <= 0; the composite row M(m) = 2^(m-1) - N(m) (CONTEXT.md:93).
Rows from pi_2pow.txt (pi(2^r), r = 0..92), the list of unit 0643. Exploratory: no prereg."""
import json
from math import comb

pi = [int(l) for l in open("pi_2pow.txt") if l.strip()]
def N(m): return 0 if m <= 0 else pi[m] - pi[m - 1]
def M(m): return 0 if m <= 0 else 2 ** (m - 1) - N(m)
def cell(f, r, d): return sum((-1) ** k * comb(d, k) * f(r - k) for k in range(d + 1))

out = {"cells": {}}
for r, d in [(2, 1), (4, 1), (8, 3), (20, 6), (21, 6), (30, 10)]:
    p, c = cell(N, r, d), cell(M, r, d)
    out["cells"][f"{r}_{d}"] = {"prime": p, "composite": c, "sum": p + c, "power": 2 ** (r - 1 - d),
                                "identity": p + c == 2 ** (r - 1 - d)}
out["depth6_start_rows"] = {str(r): cell(N, r, 6) for r in range(-1, 10)}
out["depth6_rows_1_6_nonzero"] = all(cell(N, r, 6) != 0 for r in range(1, 7))
json.dump(out, open("counter.json", "w"), indent=1)
print(json.dumps(out))
