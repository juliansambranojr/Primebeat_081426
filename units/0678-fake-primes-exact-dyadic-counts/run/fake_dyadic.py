# Fake (Beurling) primes on the lattice u = i/B (u = log2 of the prime), multiplicities allowed.
# Fake integers: all products; count at lattice point n from n*a_n = sum_{j<=n} sigma_j a_{n-j}, sigma_j = sum_{d|j} d*p_d.
# Constraint (the table's fact): exactly 2^(r-1) fake integers in row r = (r-1, r] (lattice points (r-1)B < n <= rB).
# Composites in row r depend only on primes in earlier rows (a product of two primes >= 2 with one in row r lies past row r),
# so the prime count of row r is forced: P_r = 2^(r-1) - C_r. Only the placement inside the row is free.
import sys, json, math
from mpmath import li, mpf
B, R = int(sys.argv[1]), int(sys.argv[2])
policy = sys.argv[3]
n_max = R * B
divs = [[] for _ in range(n_max + 1)]
for d in range(1, n_max + 1):
    for j in range(d, n_max + 1, d): divs[j].append(d)
p = [0] * (n_max + 1); a = [0] * (n_max + 1); a[0] = 1; sigma = [0] * (n_max + 1)
def comp(n):  # a_n with p_n = 0
    s = sum(sigma[j] * a[n - j] for j in range(1, n))
    sig_wo = sum(d * p[d] for d in divs[n] if d != n)
    s += sig_wo * a[0]
    assert s % n == 0, (n, s)
    return s // n, sig_wo
out = {"B": B, "R": R, "policy": policy, "rows": []}
for r in range(1, R + 1):
    pts = list(range((r - 1) * B + 1, r * B + 1))
    cs = {}; sw = {}
    for n in pts:
        cs[n], sw[n] = comp(n); sigma[n] = sw[n]
    C = sum(cs.values()); P = 2 ** (r - 1) - C
    if P < 0: out["rows"].append({"r": r, "C": C, "P": P, "broke": True}); break
    # placement policy; row 1 holds one fake prime, at u = 1 (the prime 2), so every fake prime is >= 2
    if r == 1: w = {pts[-1]: 1.0}
    elif policy == "bottom": w = {pts[0]: 1.0}
    elif policy == "top": w = {pts[-1]: 1.0}
    elif policy == "smooth": w = {n: 2 ** (n / B) / (n / B) for n in pts}
    elif policy.startswith("swing"):  # top for T rows, bottom for T rows
        T = int(policy[5:]); w = {pts[-1]: 1.0} if (r // T) % 2 == 0 else {pts[0]: 1.0}
    tot = sum(w.values()); alloc = {n: int(P * w[n] / tot) for n in w}
    rem = P - sum(alloc.values())
    for n in sorted(w, key=lambda n: -(P * w[n] / tot - alloc[n]))[:rem]: alloc[n] += 1
    for n in pts:
        p[n] = alloc.get(n, 0); a[n] = cs[n] + p[n]; sigma[n] = sw[n] + n * p[n]
    assert sum(a[n] for n in pts) == 2 ** (r - 1)
    L = li(mpf(2) ** r) - li(mpf(2) ** (r - 1)) if r >= 2 else mpf(1)
    out["rows"].append({"r": r, "P": P, "li_row": float(L), "ratio": float(P / L), "resid_over_sqrt": float((P - L) / mpf(2) ** (r / 2))})
last = out["rows"][-1]
summary = {"B": B, "R": R, "policy": policy, "last_row": last["r"], "broke": bool(last.get("broke"))}
if not last.get("broke"):
    summary.update(ratio_last=round(last["ratio"], 4), resid_over_sqrt_last=round(last["resid_over_sqrt"], 2))
else:
    summary.update(negative_primes=last["P"])
json.dump({"summary": summary, "rows": out["rows"]}, open(f"fake_{policy}_B{B}_R{R}.json", "w"), indent=1)
print(json.dumps(summary))
