# Gelfond-Schnirelman at one scale, in m variables (the copies). For an integer polynomial P of degree <= n in each
# of m variables, int_{[0,1]^m} P^2 is a positive rational with denominator dividing lcm(1..2n+1)^m = e^(m psi(2n+1)).
# So m*psi(2n+1) >= -log int P^2 for every nonzero P: m copies of psi at the same scale (Alpoge's m lifts) against one
# size (his covolume). The best P is the shortest vector of the lattice with Gram matrix H^(tensor m),
# H_ij = 1/(i+j+1) (Hilbert). Per-variable exponent e(m,n) = -log(lambda_1^2)/m. Products of one-variable P give
# e(m,n) >= e(1,n); the question is whether more variables raise it toward psi(2n+1).
import sys, json, math, itertools
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 400
def lll(G, delta=mp.mpf("0.99")):
    N = len(G); U = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    def gram(U):
        return [[sum(U[i][a] * sum(G[a][b] * U[j][b] for b in range(N)) for a in range(N)) for j in range(N)] for i in range(N)]
    Gb = [[mp.mpf(x) for x in row] for row in G]
    def gs(Gb):
        mu = [[mp.mpf(0)] * N for _ in range(N)]; Bs = [mp.mpf(0)] * N
        for i in range(N):
            for j in range(i):
                mu[i][j] = (Gb[i][j] - sum(mu[j][k] * mu[i][k] * Bs[k] for k in range(j))) / Bs[j]
            Bs[i] = Gb[i][i] - sum(mu[i][k] ** 2 * Bs[k] for k in range(i))
        return mu, Bs
    k = 1; mu, Bs = gs(Gb); it = 0
    while k < N and it < 200000:
        it += 1
        for j in range(k - 1, -1, -1):
            q = int(mp.nint(mu[k][j]))
            if q:
                U[k] = [U[k][t] - q * U[j][t] for t in range(N)]
                # update Gram rows/cols for vector k
                for t in range(N):
                    Gb[k][t] = Gb[k][t] - q * Gb[j][t]
                for t in range(N):
                    Gb[t][k] = Gb[k][t] if t != k else Gb[t][k]
                Gb[k][k] = sum(Gb[k][t] * 0 for t in range(0)) + Gb[k][k] - q * Gb[k][j]
                mu, Bs = gs(Gb)
        if Bs[k] >= (delta - mu[k][k - 1] ** 2) * Bs[k - 1]:
            k += 1
        else:
            U[k], U[k - 1] = U[k - 1], U[k]; Gb[k], Gb[k - 1] = Gb[k - 1], Gb[k]
            for row in Gb: row[k], row[k - 1] = row[k - 1], row[k]
            mu, Bs = gs(Gb); k = max(k - 1, 1)
    return U, Gb
def psi(x):
    s = 0.0
    for p in range(2, x + 1):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            pk = p
            while pk <= x: s += math.log(p); pk *= p
    return s
out = {}
for m, n in [(1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (1, 5), (2, 5), (1, 8), (1, 12), (1, 16)]:
    idx = list(itertools.product(range(n + 1), repeat=m)); N = len(idx)
    G = [[mp.mpf(1) / mp.fprod(a + b + 1 for a, b in zip(I, J)) for J in idx] for I in idx]
    U, Gb = lll(G)
    best = min(Gb[i][i] for i in range(N))
    e = float(-mp.log(best) / m)
    ps = psi(2 * n + 1)
    out[f"m{m}_n{n}"] = {"m": m, "n": n, "dim": N, "per_variable_exponent": round(e, 4), "psi_2n_plus_1": round(ps, 4),
                         "share_of_psi": round(e / ps, 4)}
    print(m, n, N, round(e, 4), round(ps, 4), round(e / ps, 4), flush=True)
json.dump(out, open(sys.argv[1], "w"), indent=1)
