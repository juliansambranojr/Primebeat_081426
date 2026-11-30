import random
from collections import Counter
SRC = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
OUT = "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/C/baseline_out.txt"
pi = [int(x) for x in open(SRC).read().split()]
R = 92
Nreal = [0] + [pi[m] - pi[m-1] for m in range(1, R+1)]
f = open(OUT, "w")

def table(N, p):
    T = {}
    for r in range(R+1): T[(r, 0)] = N[r] % p
    for d in range(R):
        for r in range(d+1, R+1):
            T[(r, d+1)] = (T[(r, d)] - T[(r-1, d)]) % p
    return T

def stats(N, p):
    T = table(N, p)
    cells = [(r, d) for r in range(2, R+1) for d in range(1, r)]
    z = sum(1 for c in cells if T[c] == 0)
    # side-k zero triangles: corner (r,d) with cells (r+i, d+j), i+j<=k-1 ... count of corners admitting side>=2,>=3,>=4
    ge = Counter()
    for (r, d) in cells:
        k = 0
        while True:
            ok = True
            for i in range(k+1):
                for j in range(k+1-i):
                    c = (r+i, d+j)
                    if c[0] > R or not (1 <= c[1] < c[0]) or T[c] != 0:
                        ok = False; break
                if not ok: break
            if not ok: break
            k += 1
        for s in range(2, k+1): ge[s] += 1
    # leading zeros per row (d=1..L all 0)
    lead = []
    for r in range(2, R+1):
        L = 0
        while L+1 < r and T[(r, L+1)] == 0: L += 1
        lead.append(L)
    # longest constant run of N mod p (m>=1)
    best = cur = 1
    for m in range(2, R+1):
        cur = cur+1 if N[m] % p == N[m-1] % p else 1
        best = max(best, cur)
    return z/len(cells), ge, sum(1 for L in lead if L >= 3), max(lead), best, lead

random.seed(12345)
TR = 200
for p in [2, 3, 5, 7, 11, 13]:
    zr, ger, l3r, lmax, runr, lead = stats(Nreal, p)
    print(f"p={p} REAL: zero frac {zr:.4f}; corners with zero-triangle side>=2,3,4,5: {[ger[s] for s in (2,3,4,5)]}; rows with >=3 leading zeros: {l3r}; max leading zeros {lmax}; longest constant run of N mod p {runr}", file=f)
    if p == 2:
        print("   leading-zero length per row r=2..92:", lead, file=f)
    acc = []
    for t in range(TR):
        N = [0] + [random.randrange(p) for _ in range(R)]
        acc.append(stats(N, p)[:5])
    import statistics as st
    print(f"p={p} RANDOM N iid uniform mod p ({TR} trials): zero frac mean {st.mean(a[0] for a in acc):.4f} sd {st.pstdev(a[0] for a in acc):.4f}; "
          f"side>=2,3,4,5 means {[round(st.mean(a[1][s] for a in acc),1) for s in (2,3,4,5)]} sd {[round(st.pstdev(a[1][s] for a in acc),1) for s in (2,3,4,5)]}; "
          f"rows>=3 lead mean {st.mean(a[2] for a in acc):.2f}; max lead mean {st.mean(a[3] for a in acc):.2f}; longest run mean {st.mean(a[4] for a in acc):.2f}", file=f)
    zs = sorted(a[0] for a in acc)
    print(f"   real zero frac rank among random: {sum(1 for x in zs if x < zr)} of {TR} below", file=f)
f.close()
print(open(OUT).read())
