import sys; sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/D")
from table import build
T, C = build()
print("cells", len(T))
print("prime zeros", sorted(k for k, v in T.items() if v == 0))
print("composite zeros", sorted(k for k, v in C.items() if v == 0))
for d in range(4, 9):
    print("d", d, [T[(r, d)] for r in range(18, 23)])
# forced identity checks
bad = 0
for (r, d), v in T.items():
    if (r-1, d) in T and (r, d+1) in T:
        if (v == T[(r-1, d)]) != (T[(r, d+1)] == 0): bad += 1
        if (v == T[(r, d+1)]) != (T[(r-1, d)] == 0): bad += 1
        if (T[(r, d+1)] == -T[(r-1, d)]) != (v == 0): bad += 1
print("forced-identity mismatches", bad)
# composite recurrence check
badc = sum(1 for (r, d) in C if (r-1, d) in C and (r, d+1) in C and C[(r, d+1)] != C[(r, d)] - C[(r-1, d)])
print("composite recurrence mismatches", badc)
