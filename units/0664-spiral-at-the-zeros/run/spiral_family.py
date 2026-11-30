# Combined spiral of the harmonic family (unit 0609's: zeros with cos(gamma log 2) < 0) at the four zeros.
# Per-zero complex row part z_k(m) = Ei(m rho L) - Ei((m-1) rho L); its real contribution is -2 Re.
# Family resultant F(r,d) = sum over the family of -2 * (backward difference of z_k)(r,d), a complex number;
# Re F is the family's share of the cell, arg F its angle. Smooth part: Riemann R. First 2000 zeros.
import sys, math, random, json
import numpy as np
from mpmath import mp, mpc, ei, riemannr, mpf, log
mp.dps = 20
pi_ = [int(x) for x in open(sys.argv[1])]
g = np.array([float(x) for x in open(sys.argv[2]).read().split()[:2000]])
M = 40; L2 = float(log(2)); K = len(g)
N = np.array([0] + [pi_[m] - pi_[m-1] for m in range(1, M + 1)], dtype=float)
def table(row):
    T = np.zeros((M + 1, M + 1), dtype=row.dtype); T[:, 0] = row
    for d in range(1, M + 1):
        T[1:, d] = T[1:, d-1] - T[:-1, d-1]; T[0, d] = T[0, d-1]
    return T
Tt = table(N)
Ts = table(np.array([0.0] + [float(riemannr(mpf(2)**m) - riemannr(mpf(2)**(m-1))) for m in range(1, M + 1)]))
near = np.cos(g * L2) < 0
Znear = np.zeros(M + 1, dtype=complex); Zfar = np.zeros(M + 1, dtype=complex)
for k, gam in enumerate(g):
    rho = mpc(0.5, gam); prev = 0
    for m in range(1, M + 1):
        cur = ei(m * rho * L2); z = -2 * complex(cur - prev); prev = cur
        if near[k]: Znear[m] += z
        else: Zfar[m] += z
Fn = table(Znear); Ff = table(Zfar)
def rep(r, d):
    fn, ff = Fn[r, d], Ff[r, d]
    return {"cell": int(Tt[r, d]), "smooth": round(Ts[r, d], 2), "near_re": round(fn.real, 2), "far_re": round(ff.real, 2),
            "recon": round(Ts[r, d] + fn.real + ff.real, 2), "near_abs": round(abs(fn), 2),
            "near_angle": round(math.atan2(fn.imag, fn.real) % (2 * math.pi), 3),
            "near_re_over_smooth": round(fn.real / Ts[r, d], 3) if Ts[r, d] else None}
groups = {"zeros": [(2,1),(4,1),(8,3),(20,6)], "near_misses": [(13,5),(15,4),(17,5)],
          "neighbours": [(19,6),(21,6),(20,5),(20,7)]}
out = {"zeros_used": K, "family_size": int(near.sum())}
for gname, cs in groups.items():
    print("==", gname)
    for r, d in cs:
        a = rep(r, d); out[f"{r}_{d}"] = a
        print(f"  ({r},{d}) cell {a['cell']:>6d} smooth {a['smooth']:9.2f} family {a['near_re']:9.2f} rest {a['far_re']:8.2f} recon {a['recon']:9.2f} | family |F| {a['near_abs']:8.2f} angle {a['near_angle']:.3f} Re/smooth {a['near_re_over_smooth']}")
random.seed(1)
samp = random.sample([(r, d) for r in range(8, M + 1) for d in range(1, 13) if d < r - 1], 60)
angs = sorted(round(math.atan2(Fn[r, d].imag, Fn[r, d].real) % (2 * math.pi), 2) for r, d in samp)
ros = sorted(round(Fn[r, d].real / Ts[r, d], 2) for r, d in samp)
print("family angle at 60 random cells:", angs)
print("family Re/smooth at 60 random cells:", ros)
out["random_angles"] = angs; out["random_re_over_smooth"] = ros
json.dump(out, open(sys.argv[3], "w"), indent=1)
