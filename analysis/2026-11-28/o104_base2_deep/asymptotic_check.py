# EXPLORATORY: the closed-form deep-engine term against the exact binomial engine, base 2, edges q = 2, 8, 32 at
# depths 200, 600, 1500, four heights. term(r, d) = -2 * integral_0^inf exp(phi(z - u)) du,
# phi(y) = r y + (d+1) log(1 - e^-y) - log y, z = rho log 2 (rows >= 2 only, so q >= 2); endpoint expansion to third
# order: -2 e^phi(z) [1/A + B/A^3 + 3B^2/A^5 - C/A^4], A, B, C the first three derivatives of phi at z.
import sys, math, cmath, json, numpy as np
sys.path.insert(0, '/home/user/Primebeat_081426')
import O103_edge_excess_multibase as O3
L2 = math.log(2); LG = math.log(1 + 2 ** -0.5)
gams = [14.134725141734693, 40.918719012147495, 1000.5, 9877.78]
cells = [(d + q, d) for d in (200, 600, 1500) for q in (2, 8, 32)]
R = max(r for r, d in cells); W = np.zeros((len(cells), R + 1))
for i, (r, d) in enumerate(cells):
    j = np.arange(d + 1)
    lw = np.array([math.lgamma(d + 1) - math.lgamma(k + 1) - math.lgamma(d - k + 1) for k in j]) + (r - j) * L2 / 2 - (r * L2 / 2 + d * LG)
    W[i, r - j] = ((-1.0) ** j) * np.exp(lw)
C, obs, sig = O3.terms(np.array(gams), W, R, L2)
rows = []
for i, (r, d) in enumerate(cells):
    lsc = r * L2 / 2 + d * LG
    for k, g in enumerate(gams):
        z = complex(0.5, g) * L2; e = cmath.exp(-z)
        phi = r * z + (d + 1) * cmath.log(1 - e) - cmath.log(z) - lsc
        A = r + (d + 1) * e / (1 - e) - 1 / z; B = -(d + 1) * e / (1 - e) ** 2 + 1 / z ** 2; Cc = (d + 1) * e * (1 + e) / (1 - e) ** 3 - 2 / z ** 3
        a3 = -2 * cmath.exp(phi) * (1 / A + B / A ** 3 + 3 * B * B / A ** 5 - Cc / A ** 4)
        ex = complex(C[i, k])
        rows.append({"r": r, "d": d, "gamma": g, "abs_exact": abs(ex), "abs_closed": abs(a3), "rel_diff": abs(a3 - ex) / abs(ex)})
out = {"rows": rows, "rel_diff_max_where_exact_above_1e-12": max(x["rel_diff"] for x in rows if x["abs_exact"] > 1e-12),
       "abs_diff_max_where_exact_below_1e-12": max(abs(x["abs_closed"] - x["abs_exact"]) for x in rows if x["abs_exact"] <= 1e-12)}
json.dump(out, open('/home/user/Primebeat_081426/analysis/2026-11-28/o104_base2_deep/asymptotic_check_output.json', 'w'), indent=1)
print(out["rel_diff_max_where_exact_above_1e-12"], out["abs_diff_max_where_exact_below_1e-12"])
