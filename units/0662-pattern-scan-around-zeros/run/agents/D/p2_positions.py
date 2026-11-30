# Pattern 2: zeros and near misses, positions (exploratory)
import sys
sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/D")
from table import build
from fractions import Fraction
T, C = build()
rel = lambda k: abs(T[k]) / 2**(k[0]-1-k[1])
sg = lambda v: '+' if v > 0 else ('-' if v < 0 else '0')
lastneg = {}; firstneg = {}; nneg = {}; nchg = {}
for d in range(1, 92):
    rows = [r for r in range(d+1, 93)]
    neg = [r for r in rows if T[(r, d)] < 0]
    lastneg[d] = max(neg) if neg else None; firstneg[d] = min(neg) if neg else None; nneg[d] = len(neg)
    s = [sg(T[(r, d)]) for r in rows if T[(r, d)] != 0]
    nchg[d] = sum(1 for a, b in zip(s, s[1:]) if a != b)
print("per depth (d: first neg row, last neg row, #neg cells, #sign changes along rows, top-3 smallest |T| (r,T), top-3 smallest |T|/2^(r-1-d) (r,T,ratio))")
for d in range(1, 31):
    cells = [(r, d) for r in range(d+1, 93)]
    a = sorted(cells, key=lambda k: (abs(T[k]), k[0]))[:3]
    b = sorted(cells, key=lambda k: (rel(k), k[0]))[:3]
    print(f"d={d:2d} firstneg={firstneg[d]} lastneg={lastneg[d]} nneg={nneg[d]} nchg={nchg[d]} | abs:", [(k[0], T[k]) for k in a], "| rel:", [(k[0], T[k], f"{rel(k):.2e}") for k in b])
print("depths 31-91: last negative row (None = no negative cell):", {d: lastneg[d] for d in range(31, 92)})
print("depths whose last negative row is 92 (still negative at the table edge):", [d for d in range(1, 92) if lastneg[d] == 92])
# global near misses
allk = sorted(T, key=lambda k: (rel(k), k))
print("\nglobal 25 smallest |T|/2^(r-1-d):")
for k in allk[:25]: print("  ", k, T[k], f"{rel(k):.3e}")
print("\ncells with 0 < |T| <= 30 and d >= 2 (all):")
small = sorted([k for k in T if 0 < abs(T[k]) <= 30 and k[1] >= 2], key=lambda k: (k[0], k[1]))
print("  count", len(small), "max row", max(k[0] for k in small))
print("  ", [(k, T[k]) for k in small if k[0] >= 10])
# position table
def info(k):
    r, d = k; v = T[k]
    rowb = ''.join(sg(T[(rr, d)]) for rr in range(max(d+1, r-8), r))
    diag = ''.join(sg(T[(r-j, d-j)]) for j in range(min(d-1, 8), 0, -1))
    dep = ''.join(sg(T[(r, dd)]) for dd in range(1, d))
    anti = ''.join(sg(T[(r-j, d+j)]) for j in range(min(8, (r-d-1)//2), 0, -1) if (r-j, d+j) in T)
    ln = lastneg[d]
    return (f"{str(k):9s} T={v:6d} 2^(r-1-d)={2**(r-1-d):8d} rel={rel(k):.3e} r-d={r-d:3d} r/d={r/d:6.3f} "
            f"r%2={r%2} r%3={r%3} r%4={r%4} r%5={r%5} r%6={r%6} d%2={d%2} d%3={d%3} (r-d)%2={(r-d)%2} (r-d)%3={(r-d)%3} | "
            f"lastneg(d)={ln} r-lastneg={None if ln is None else r-ln} firstneg(d)={firstneg[d]} | "
            f"row-before(d fixed,r-8..r-1)={rowb} diag-before(r-d fixed)={diag} depths 1..d-1 at row r={dep} anti-diag-before (r-j,d+j)={anti} "
            f"| next along row: {[T[(r+j, d)] for j in (1,2,3) if (r+j, d) in T]} C={C[k]}")
targets = [(2, 1), (4, 1), (8, 3), (20, 6), (15, 4), (17, 5), (13, 5), (14, 8), (10, 3)]
# add the 6 smallest-rel nonzero cells with r>=10 not already listed
extra = [k for k in allk if T[k] != 0 and k[0] >= 10 and k not in targets][:6]
print("\nposition table (zeros, the two named near misses, then 6 smallest nonzero |T|/2^(r-1-d) with r>=10):")
for k in targets + extra: print(info(k))
# r-d of zeros vs lastneg
print("\nfor each zero/near miss: is r > lastneg(d)? ", {k: (lastneg[k[1]], (lastneg[k[1]] is None or k[0] > lastneg[k[1]])) for k in targets + extra})
# min over cells after lastneg per depth (the positive tail): smallest rel in the tail
print("\nper depth 1..20: smallest |T|/2^(r-1-d) among cells with r > lastneg(d) (positive tail), and among r <= lastneg(d):")
for d in range(1, 21):
    ln = lastneg[d]
    tail = [(r, d) for r in range(d+1, 93) if ln is None or r > ln]
    head = [(r, d) for r in range(d+1, 93) if ln is not None and r <= ln]
    t = min(tail, key=rel) if tail else None
    h = min(head, key=rel) if head else None
    print(f"  d={d:2d} lastneg={ln} tail-min={t} T={T[t] if t else None} rel={rel(t) if t else float('nan'):.3e} tail-len={len(tail)} | head-min={h} T={T[h] if h else None} rel={rel(h) if h else float('nan'):.3e}")
