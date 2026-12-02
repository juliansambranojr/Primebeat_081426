# Spiral test: each zeta zero rho adds to row m the term -2 Re[Ei(rho m L) - Ei(rho (m-1) L)], L = log 2.
# Its complex form C_k(r,d) is the d-th backward difference of that over rows. Angle = arg(-C_k).
import sys, json, random
from mpmath import mp, zetazero, ei, li, log, mpf, arg, pi, binomial
mp.dps = 30
L = log(2)
pi_ = [int(x) for x in open(sys.argv[1])]
N = [0] + [pi_[m] - pi_[m-1] for m in range(1, len(pi_))]
def cell(f, r, d): return sum((-1)**j * binomial(d, j) * f(r - j) for j in range(d + 1))
K = 60
rhos = [zetazero(k) for k in range(1, K + 1)]
def rowz(rho, m): return (ei(rho*m*L) - ei(rho*(m-1)*L)) if m >= 2 else ei(rho*m*L) if m == 1 else 0
def Lrow(m): return (li(mpf(2)**m) - li(mpf(2)**(m-1))) if m >= 2 else 0
def analyse(r, d):
    Cs = [cell(lambda m: rowz(rho, m), r, d) for rho in rhos]
    terms = [(-2*C.real, C, k+1) for k, C in enumerate(Cs)]
    smooth = cell(Lrow, r, d)
    zsum = sum(t[0] for t in terms)
    top = sorted(terms, key=lambda t: -abs(t[1]))[:3]
    actual = int(cell(lambda m: N[m], r, d))
    return {"cell": actual, "smooth": float(smooth), "zero_sum": float(zsum), "recon": float(smooth + zsum),
            "top": [(k, round(float(abs(2*C)), 2), round(float(arg(-C) % (2*pi)), 3)) for _, C, k in top]}
cells = {"zeros": [(2,1),(4,1),(8,3),(20,6)], "near": [(13,5),(15,4),(17,5)],
         "neighbours": [(19,6),(21,6),(20,5),(20,7),(19,5)]}
res = {g: {f"{r}_{d}": analyse(r, d) for r, d in cs} for g, cs in cells.items()}
for g, v in res.items():
    print("==", g)
    for c, a in v.items():
        print(f"  {c:6s} cell {a['cell']:>7d} smooth {a['smooth']:10.2f} zeros(60) {a['zero_sum']:10.2f} recon {a['recon']:10.2f}  top(k,|amp|,angle): {a['top']}")
# angle of the first zero at every cell rows 8..40, depth 1..12: where do the four zeros fall?
random.seed(1)
samp = random.sample([(r, d) for r in range(8, 41) for d in range(1, 13) if d < r - 1], 40)
ang1 = []
for r, d in samp:
    C = cell(lambda m: rowz(rhos[0], m), r, d)
    ang1.append(float(arg(-C) % (2*pi)))
print("first-zero angle at 40 random cells (sorted):", sorted(round(a, 2) for a in ang1))
print("first-zero angle at the zeros:", {c: next(t[2] for t in [(k, 0, a) for k, _, a in v['top']] if True) for c, v in res['zeros'].items()})
for c in ["2_1","4_1","8_3","20_6","13_5","15_4","17_5"]:
    r, d = map(int, c.split("_"))
    C = cell(lambda m: rowz(rhos[0], m), r, d)
    print(f"  {c}: first-zero angle {float(arg(-C) % (2*pi)):.3f}  amp {float(abs(2*C)):.2f}")
json.dump(res, open("/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/spiral.json", "w"), indent=1, default=str)
