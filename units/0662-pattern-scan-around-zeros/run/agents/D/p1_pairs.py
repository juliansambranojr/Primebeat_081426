# Pattern 1: equal / opposite pairs at offsets up to Chebyshev distance 4 (exploratory)
import sys, random, statistics
sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/D")
from table import build
T, C = build()
OFFS = [(dr, dd) for dr in range(0, 5) for dd in range(-4, 5) if (dr > 0 or dd > 0)]
# pair = cell a=(r,d), cell b=(r-dr, d+dd)... define b = (r+dr, d+dd) so dr>=0
def forced(dr, dd, rel):
    # rel 'eq' or 'opp'; a=(r,d), b=(r+dr,d+dd)
    if rel == 'eq' and (dr, dd) == (1, 0): return True      # T(r+1,d)=T(r,d) iff T(r+1,d+1)=0
    if rel == 'eq' and (dr, dd) == (0, 1): return True      # T(r,d)=T(r,d+1) iff T(r-1,d)=0
    if rel == 'opp' and (dr, dd) == (1, 1): return True     # T(r+1,d+1)=-T(r,d) iff T(r+1,d)=0
    return False
def pairs(V, near=None):
    out = []
    for (r, d), a in V.items():
        for dr, dd in OFFS:
            b_k = (r+dr, d+dd)
            if b_k not in V: continue
            b = V[b_k]
            if a == 0 and b == 0:
                out.append(((r, d), b_k, 'zz', a, b)); continue
            if a == 0 or b == 0: continue
            for rel, ok in (('eq', a == b), ('opp', a == -b)):
                if ok and not forced(dr, dd, rel):
                    out.append(((r, d), b_k, rel, a, b))
    return out
def near_pairs(V, tol, minabs=10):
    n = 0; lst = []
    for (r, d), a in V.items():
        if abs(a) < minabs: continue
        for dr, dd in OFFS:
            b_k = (r+dr, d+dd)
            if b_k not in V: continue
            b = V[b_k]
            if abs(b) < minabs: continue
            m = max(abs(a), abs(b))
            for rel, diff in (('eq', a-b), ('opp', a+b)):
                if diff != 0 and abs(diff) <= tol*m and not forced(dr, dd, rel):
                    n += 1; lst.append(((r, d), b_k, rel, a, b, abs(diff)/m))
    return n, lst
def count(V):
    p = pairs(V)
    return sum(1 for x in p if x[2] in ('eq', 'opp')), sum(1 for x in p if x[2] == 'eq'), sum(1 for x in p if x[2] == 'opp')
def shuffled(V, block=None, rng=None):
    W = {}
    groups = {}
    for (r, d) in V:
        key = (d,) if block is None else (d, (r - d) // block)
        groups.setdefault(key, []).append((r, d))
    for key, ks in groups.items():
        vals = [V[k] for k in ks]; rng.shuffle(vals)
        for k, v in zip(ks, vals): W[k] = v
    return W
rng = random.Random(20261129)
NSH = 200
for name, V in (('PRIME', T), ('COMPOSITE', C)):
    print("=" * 70); print(name, "cells", len(V))
    p = pairs(V)
    tot, eq, opp = count(V)
    zz = sum(1 for x in p if x[2] == 'zz')
    print(f"observed non-forced exact pairs (nonzero values): total {tot}  equal {eq}  opposite {opp}  ; zero-zero pairs {zz}")
    # forced pairs present (check)
    fz = 0
    for (r, d), a in V.items():
        for dr, dd in [(1, 0), (0, 1), (1, 1)]:
            b_k = (r+dr, d+dd)
            if b_k in V and a != 0:
                b = V[b_k]
                if forced(dr, dd, 'eq') and a == b: fz += 1
                if forced(dr, dd, 'opp') and a == -b: fz += 1
    print("forced-type pairs present (excluded):", fz)
    # per offset
    by = {}
    for x in p:
        if x[2] == 'zz': continue
        off = (x[1][0]-x[0][0], x[1][1]-x[0][1]); by[(off, x[2])] = by.get((off, x[2]), 0) + 1
    print("by offset (dr,dd) from (r,d) to (r+dr,d+dd):", sorted(by.items()))
    # value-size distribution
    sizes = [abs(x[3]) for x in p if x[2] != 'zz']
    print("abs values of paired cells: <=10:", sum(s <= 10 for s in sizes), " 11-100:", sum(10 < s <= 100 for s in sizes),
          " 101-1000:", sum(100 < s <= 1000 for s in sizes), " >1000:", sum(s > 1000 for s in sizes))
    print("pairs with |value|>10:")
    for x in p:
        if x[2] != 'zz' and abs(x[3]) > 10: print("  ", x)
    for block, label in ((None, 'shuffle within depth'), (4, 'shuffle within depth, blocks of 4 diagonals r-d'), (2, 'shuffle within depth, blocks of 2 diagonals r-d')):
        res = [count(shuffled(V, block, rng)) for _ in range(NSH)]
        for i, nm in enumerate(('total', 'equal', 'opp')):
            xs = [z[i] for z in res]
            print(f"  baseline [{label}] {nm}: mean {statistics.mean(xs):.2f} sd {statistics.pstdev(xs):.2f} min {min(xs)} max {max(xs)}  (obs {(tot, eq, opp)[i]}; frac shuffles >= obs {sum(1 for x in xs if x >= (tot, eq, opp)[i])/NSH:.3f})")
    for tol in (0.001, 0.01):
        n, lst = near_pairs(V, tol)
        bl = [near_pairs(shuffled(V, 4, rng), tol)[0] for _ in range(50)]
        bl2 = [near_pairs(shuffled(V, None, rng), tol)[0] for _ in range(50)]
        print(f"near pairs |a-b| or |a+b| <= {tol}*max(|a|,|b|), both |.|>=10, nonzero diff: obs {n}; baseline blocks-of-4 mean {statistics.mean(bl):.1f} sd {statistics.pstdev(bl):.1f}; baseline whole-depth mean {statistics.mean(bl2):.1f} sd {statistics.pstdev(bl2):.1f}")
        if tol == 0.001:
            for x in sorted(lst, key=lambda z: z[5])[:25]: print("   ", x)
    # windows
    ZEROS = [(2, 1), (4, 1), (8, 3), (20, 6)]
    WIN = {(20, 6): (14, 26, 3, 9), (8, 3): (2, 14, 1, 6), (4, 1): (2, 10, 1, 4), (2, 1): (2, 8, 1, 4)}
    for z in ZEROS:
        r0, d0 = z; a1, a2, b1, b2 = WIN[z]
        inw = lambda k: a1 <= k[0] <= a2 and b1 <= k[1] <= b2
        W = [x for x in p if inw(x[0]) and inw(x[1])]
        print(f"-- window around {z}: rows {a1}-{a2}, depths {b1}-{b2}: {len(W)} pairs (incl. zero-zero)")
        for x in sorted(W, key=lambda x: (max(x[0][0], x[1][0]), x[0])):
            mr = max(x[0][0], x[1][0]); mn = min(x[0][0], x[1][0])
            tag = 'BEFORE' if mr < r0 else ('AFTER' if mn > r0 else 'SPANS/AT')
            print(f"   {tag:8s} {x[0]}={x[3]}  {x[1]}={x[4]}  {x[2]}")
        n, lst = near_pairs(V, 0.05)
        Wn = [x for x in lst if inw(x[0]) and inw(x[1])]
        print(f"   near (<=5%, both |.|>=10) in window: {len(Wn)}")
        for x in sorted(Wn, key=lambda x: (max(x[0][0], x[1][0]), x[0])):
            mr = max(x[0][0], x[1][0]); mn = min(x[0][0], x[1][0])
            tag = 'BEFORE' if mr < r0 else ('AFTER' if mn > r0 else 'SPANS/AT')
            print(f"   {tag:8s} {x[0]}={x[3]}  {x[1]}={x[4]}  {x[2]}  rel {x[5]:.4f}")
# cross: prime at one cell equals +-composite at another (offset incl. 0)
print("=" * 70); print("CROSS prime/composite (offset Chebyshev<=4, incl. same cell), nonzero values")
cr = []
for (r, d), a in T.items():
    if a == 0: continue
    for dr in range(-4, 5):
        for dd in range(-4, 5):
            k = (r+dr, d+dd)
            if k in C and C[k] != 0 and abs(C[k]) == abs(a): cr.append(((r, d), a, k, C[k]))
print("count", len(cr), " with |value|>10:", sum(1 for x in cr if abs(x[1]) > 10))
for x in cr:
    if abs(x[1]) > 10: print("  ", x)
