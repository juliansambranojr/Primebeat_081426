# Each cell is its left neighbour plus the cell one depth below:
# T(r,d) = T(r-1,d) + T(r,d+1). Where those two parents share a sign the cell is not 0.
# Count, in the corner d < r < 6d+74 to row 92, which cells the rule settles.
import json
pi = [int(x) for x in open("pi_2pow.txt")]
R = len(pi) - 1
row = [0] + [pi[m] - pi[m - 1] for m in range(1, R + 1)]
T = {(r, 0): row[r] for r in range(R + 1)}
for d in range(1, R + 1):
    for r in range(d, R + 1):
        T[(r, d)] = T[(r, d - 1)] - T[(r - 1, d - 1)]
sg = lambda x: (x > 0) - (x < 0)
same = differ = edge = 0
zeros = []
per = {}
for r in range(2, R + 1):
    for d in range(1, r):
        if T[(r, d)] == 0:
            zeros.append((r, d))
        if r >= 6 * d + 74:
            continue
        if d + 1 >= r or d >= r - 1:
            edge += 1
            continue
        a, c = sg(T[(r - 1, d)]), sg(T[(r, d + 1)])
        if a != 0 and a == c:
            same += 1
        else:
            differ += 1
            per[d] = per.get(d, 0) + 1
out = {
    "rows_to": R,
    "zeros": [f"{r}_{d}" for r, d in zeros],
    "zero_parents": {f"{r}_{d}": {"left": T[(r - 1, d)], "below": T[(r, d + 1)]} for r, d in zeros},
    "corner_cells": same + differ + edge,
    "corner_same_sign": same,
    "corner_differ": differ,
    "corner_edge": edge,
    "differ_by_depth": {str(d): per[d] for d in [1, 3, 6, 10, 15]},
    "differ_max_per_depth": max(per.values()),
}
# Any rows obey the rule: the squares give 0 at every cell from depth 3.
P = {(r, 0): r * r for r in range(30)}
for d in range(1, 30):
    for r in range(d, 30):
        P[(r, d)] = P[(r, d - 1)] - P[(r - 1, d - 1)]
out["squares_rows_to"] = 29
out["squares_nonzero_from_depth3"] = sum(1 for (r, d), v in P.items() if d >= 3 and v != 0)
json.dump(out, open("parents.json", "w"), indent=1)
print(json.dumps(out))
