# The odd copies on the criterion's twisted count. Alpoge's weight lambda(n) = Lambda(n) [n = 1 mod q] (1 - (n/d))
# is (1/phi(q)) sum_psi [Lambda psi - Lambda psi chi_K] over the characters psi mod q, chi_K = (./d).
# Small model of the criterion's form: q = 16, d = 7 (d = q/2 - 1 mod q, d = 7 mod 8).
# For each character chi, Chebyshev's identity is prime-free: sum_k chi(k) psi_chi(N/k) = sum_{m<=N} chi(m) log m.
# In rows (N minus N/2), at N = t 2^r times conj(chi(t)): row r appears once per copy t with chi(t) != 0.
# Far terms (k < t): sum_t conj(chi(t)) sum_{k<t} chi(k) e_chi(t 2^r / k), e_chi = row - smooth part.
# Smooth part of a row psi_chi(y) - psi_chi(y/2): y/2 for the principal character mod q, -log 2 for even others, 0 for odd.
import sys, json, math
import numpy as np
MAXN = 1 << 24
Q, DK = 16, 7
s = np.ones(MAXN + 1, dtype=bool); s[:2] = False
for i in range(2, int(MAXN ** 0.5) + 1):
    if s[i]: s[i*i::i] = False
lam_n = np.zeros(MAXN + 1)
for p in np.flatnonzero(s):
    q = int(p); lp = math.log(q)
    while q <= MAXN: lam_n[q] += lp; q *= p
logm = np.log(np.maximum(np.arange(MAXN + 1), 1))
# characters mod 16: n = (-1)^s 5^j mod 16
ind = {}
for sgn in (0, 1):
    for j in range(4):
        ind[((-1) ** sgn * pow(5, j, 16)) % 16] = (sgn, j)
M = Q * DK
def leg(n): 
    n %= DK
    return 0 if n == 0 else (1 if pow(n, (DK - 1) // 2, DK) == 1 else -1)
chars = []
for tw in (0, 1):
    for a in (0, 1):
        for b in range(4):
            tab = np.zeros(M, dtype=complex)
            for n in range(M):
                if n % 2 == 0: continue
                sg, j = ind[n % 16]
                v = (-1) ** (a * sg) * 1j ** (b * j)
                tab[n] = v * (leg(n) if tw else 1)
            chars.append({"name": ("twisted " if tw else "") + f"a{a}b{b}", "tw": tw, "principal": (tw == 0 and a == 0 and b == 0),
                          "even": bool(abs(tab[M - 1] - 1) < 1e-9), "tab": tab})
nmod = np.arange(MAXN + 1) % M
out = {}
for c in chars:
    chi_n = c["tab"][nmod]
    psi_c = np.cumsum(lam_n * chi_n)
    chi = lambda k: c["tab"][k % M]
    if c["principal"]: smooth = lambda y: y / 2
    elif c["even"]: smooth = lambda y: -math.log(2) + 0 * y
    else: smooth = lambda y: 0 * y
    row_e = lambda y: psi_c[np.floor(y).astype(int)] - psi_c[np.floor(y / 2).astype(int)] - smooth(y)
    # identity check at N = 3 * 2^10
    N = 3 * 2 ** 10; ks = np.arange(1, N + 1)
    lhs = (c["tab"][ks % M] * (psi_c[N // ks] - psi_c[(N // 2) // ks])).sum()
    Lc = np.cumsum(chi_n * logm); rhs = Lc[N] - Lc[N // 2]
    res = {"even": c["even"], "identity_gap": round(float(abs(lhs - rhs)), 6)}
    for r in range(10, 18):
        h = 2 ** (r / 2); rr = {"row_abs": round(float(abs(row_e(np.array([2.0 ** r]))[0])) / h, 4)}
        for T in (15, 63, 127):
            if T * 2 ** r > MAXN: break
            ts = [t for t in range(1, T + 1, 2) if abs(chi(t)) > 0]
            far = 0j; absum = 0.0
            for t in ts:
                ks = np.arange(1, t)
                if len(ks) == 0: continue
                y = t * 2.0 ** r / ks
                terms = np.conj(chi(t)) * c["tab"][ks % M] * row_e(y)
                far += terms.sum(); absum += np.abs(terms).sum()
            lam = len(ts)
            rr[str(T)] = {"copies": lam, "far_abs_per_copy": round(abs(far) / lam / h, 3),
                          "far_re_per_copy": round(far.real / lam / h, 3), "abs_sum_per_copy": round(absum / lam / h, 3)}
        res[str(r)] = rr
    out[c["name"]] = res
    print(c["name"], "even" if c["even"] else "odd", "gap", res["identity_gap"],
          " ".join(f"r{r}:" + "/".join(str(res[str(r)][T]["far_abs_per_copy"]) for T in ("15", "63", "127") if T in res[str(r)]) for r in range(10, 18)))
json.dump(out, open(sys.argv[1], "w"), indent=1)
