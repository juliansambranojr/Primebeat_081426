import sys, mpmath as mp
mp.mp.dps = 50
P = [int(x) for x in open(sys.argv[1]).read().split()]
def Li(x): return mp.li(x) - mp.li(2) + 2/mp.log(2)   # Stage3.Li = x/log x + int_2^x dt/log^2 t
R = {m: P[m] - Li(mp.mpf(2)**m) for m in range(1, len(P))}
W = {2*m: R[m] - R[2*m] for m in range(1, (len(P)-1)//2 + 1)}   # resid_step: R(2m) = R(m) - W(2m)
for (r, d) in [(4,1), (8,3), (20,6)]:
    c = [(-1)**k * mp.binomial(d+1, k) for k in range(d+2)]
    cell = sum(int(c[k]) * P[r-k] for k in range(d+2))
    L = sum(c[k] * Li(mp.mpf(2)**(r-k)) for k in range(d+2))
    print(f"zero ({r},{d}): count cell {cell}, smooth cell L = {mp.nstr(L,10)}")
    j, cumB = 0, mp.mpf(0)
    while (2**(j+1))*r <= len(P)-1:
        j += 1; s = 2**j
        rows = [s*(r-k) for k in range(d+2)]
        A = sum(c[k] * R[rows[k]] for k in range(d+2))
        B = sum(c[k] * W[rows[k]] for k in range(d+2)); cumB += B
        top = rows[0]
        print(f"  j={j} rows {rows[-1]}..{top} step {s}: resid cell A = {mp.nstr(A,10)}, wobble cell B_j = {mp.nstr(B,10)}, "
              f"A + L + sum B = {mp.nstr(A+L+cumB,3)}, |L|/|A| = {mp.nstr(abs(L)/abs(A),3)}, sqrt(2^top) = {mp.nstr(mp.sqrt(mp.mpf(2)**top),6)}, "
              f"max|R| in window = {mp.nstr(max(abs(R[m]) for m in rows),6)}")
