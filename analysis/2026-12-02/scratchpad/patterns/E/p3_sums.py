import sys, math
sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/E")
from common import *

T = table(N)


def stats(r, d):
    terms = [(-1) ** k * comb(d, k) * N[r - k] for k in range(d + 1)]
    ps, s = [], 0
    for t in terms:
        s += t
        ps.append(s)
    absum = sum(abs(t) for t in terms)
    kmax = max(range(d + 1), key=lambda k: abs(terms[k]))
    pos = sum(t for t in terms if t > 0)
    neg = -sum(t for t in terms if t < 0)
    return dict(terms=terms, ps=ps, total=s, absum=absum, kmax=kmax, maxterm=terms[kmax],
                pos=pos, neg=neg, rel=abs(s) / absum if absum else 0.0,
                maxps=max(abs(x) for x in ps),
                ps_sign_changes=sum(1 for a, b in zip(ps, ps[1:]) if a and b and (a > 0) != (b > 0)))


def show(r, d, tag=""):
    st = stats(r, d)
    assert st["total"] == T[r][d]
    print(f"cell ({r},{d}) = {st['total']}  {tag}")
    print("   k | row r-k | N(r-k) | factor N | C(d,k) | signed term | partial sum")
    for k in range(d + 1):
        m = r - k
        print(f"   {k} | {m} | {N[m]} | {factor(N[m])} | {comb(d,k)} | {st['terms'][k]} | {st['ps'][k]}")
    print(f"   positive terms {st['pos']}, negative terms {st['neg']}, sum|terms| {st['absum']}, "
          f"|cell|/sum|terms| {st['rel']:.5f}")
    print(f"   largest |term| at k={st['kmax']} (row {r-st['kmax']}): {st['maxterm']} = "
          f"{abs(st['maxterm'])/st['absum']:.3f} of sum|terms|; max |partial| {st['maxps']}; "
          f"partial-sum sign changes {st['ps_sign_changes']}")
    gcdN = 0
    for k in range(d + 1):
        gcdN = math.gcd(gcdN, N[r - k])
    print(f"   gcd of N(r-k), k=0..d: {gcdN}; factor of |cell|: {factor(st['total'])}")
    return st


seen = set()
for (r, d) in ZEROS:
    print("=" * 70)
    print("ZERO", (r, d))
    show(r, d, "[zero]")
    for dr in (-1, 0, 1):
        for dd in (-1, 0, 1):
            if (dr, dd) == (0, 0):
                continue
            rr, d2 = r + dr, d + dd
            if 1 <= d2 < rr <= 92:
                show(rr, d2, f"[neighbour of {(r,d)}]")
print("=" * 70)
print("NEAR MISSES")
for (r, d) in [(15, 4), (17, 5)]:
    show(r, d, "[near miss]")

# baseline: ordinary cells, d=1..8, r = d+1..60 excluding the four zeros
print("=" * 70)
print("BASELINE over ordinary cells (excluding the four zeros)")
for d in range(1, 9):
    rels, kfrac, mid, chg, cnt = [], [], 0, 0, 0
    for r in range(d + 1, 61):
        if (r, d) in ZEROS:
            continue
        st = stats(r, d)
        rels.append(st["rel"])
        kfrac.append(abs(st["maxterm"]) / st["absum"])
        if st["kmax"] in (d // 2, (d + 1) // 2):
            mid += 1
        chg += st["ps_sign_changes"]
        cnt += 1
    rels.sort()
    med = rels[len(rels) // 2]
    print(f" d={d}: cells r={d+1}..60 n={cnt}: |cell|/sum|terms| min {rels[0]:.5f} median {med:.5f} max {rels[-1]:.4f}; "
          f"largest term at middle k in {mid}/{cnt}; mean max-term share {sum(kfrac)/cnt:.3f}; "
          f"mean partial-sum sign changes {chg/cnt:.2f}")
# for each depth, the smallest nonzero |cell|/sum|terms| and where
print(" smallest |cell|/sum|terms| per depth among nonzero cells r<=92:")
for d in range(1, 11):
    best = min(((stats(r, d)["rel"], r) for r in range(d + 1, 93) if T[r][d] != 0))
    print(f"   d={d}: {best[0]:.6f} at r={best[1]} (cell {T[best[1]][d]})")
# gcd baseline: how often gcd of rows read is >1
print(" gcd of the N's read, d=1..8, r<=60: count of cells with gcd>1")
for d in range(1, 9):
    g = 0; tot = 0
    for r in range(d + 1, 61):
        x = 0
        for k in range(d + 1):
            x = math.gcd(x, N[r - k])
        tot += 1
        g += x > 1
    print(f"   d={d}: {g}/{tot}")
print(" parity of N(m), m=1..30:", [N[m] % 2 for m in range(1, 31)])
print(" index k of the largest |term|, ordinary cells r=d+1..60 (excluding zeros): {k: count}")
from collections import Counter
for d in range(1, 9):
    c = Counter(stats(r, d)["kmax"] for r in range(d + 1, 61) if (r, d) not in ZEROS)
    print(f"   d={d}: {dict(sorted(c.items()))}")
print(" partial-sum sign changes at d=6, ordinary cells r=7..60:", dict(sorted(Counter(stats(r,6)['ps_sign_changes'] for r in range(7,61) if (r,6)!=(20,6)).items())))
