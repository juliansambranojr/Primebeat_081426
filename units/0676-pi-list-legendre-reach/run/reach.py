# Per-term kernel build times of rows 24 and 25 (Legendre's formula, one term per file), from unit 0623's fresh
# builds (build_a for row 24, build_c for row 25; build_b re-checked row 24 from cache). Each time includes lake's
# startup. The growth of a row's total from 24 to 25 is extrapolated per row; memory is not modelled.
import sys, json, re, math
base = "../../0623-census-twenty-five/run/"
def terms(f, row):
    v = []
    for l in open(base + f):
        m = re.match(r"PiL(\d+)_\S+ ok (\d+)s", l)
        if m and m.group(1) == str(row): v.append(int(m.group(2)))
    return v
r24, r25 = terms("build_a.out", 24), terms("build_c.out", 25)
out = {"row24": {"terms": len(r24), "seconds": sum(r24), "mean": round(sum(r24) / len(r24), 2)},
       "row25": {"terms": len(r25), "seconds": sum(r25), "mean": round(sum(r25) / len(r25), 2)}}
g = sum(r25) / sum(r24); out["growth_per_row"] = round(g, 3)
proj = {}
for n in (26, 27, 28, 30, 35, 40, 92):
    s = sum(r25) * g ** (n - 25); proj[str(n)] = {"hours": round(s / 3600, 1), "days": round(s / 86400, 2)}
out["projected"] = proj
out["log10_days_92"] = round(math.log10(proj["92"]["days"]), 1)
out["primes_below_sqrt"] = {str(n): round(2 ** (n / 2) / math.log(2 ** (n / 2))) for n in (25, 26, 30, 92)}
print(json.dumps(out)); json.dump(out, open(sys.argv[1], "w"), indent=1)
