# Read the fast parity run on the Mac: the sources against corner-cloud's commit, the hull-walk test,
# the two check rows, and rows 81-93 with each parity recomputed from the pi list.
import json, re, subprocess, sys, pathlib, math
root = pathlib.Path(sys.argv[1]); C = "3b060cfccd74337fb735c5a9cd7ab253373048af"
def blob(f):
    return subprocess.run(["git", "-C", str(root), "show", f"{C}:analysis/2026-11-28/fast_parity/{f}"],
                          capture_output=True).stdout
src = {"commit": C, **{f"same.{f}": open(f, "rb").read() == blob(f) for f in ["fast.c", "dsum2.h", "test_dsum2.c"]}}
t = re.search(r"tests (\d+) bad (\d+)", open("test_dsum2.out").read())
src["test_dsum2.tests"], src["test_dsum2.bad"] = int(t.group(1)), int(t.group(2))

pi = [int(l) for l in open("pi_2pow.txt").read().split()]
def parse(p):
    out = {}
    for l in open(p):
        m = re.match(r"^(\d+) (\d+) (\d) (\d) .* \| list=(\d?) c=2\^(\d+) L=2\^(\d+) wall=([0-9.]+)$", l.strip())
        if m:
            out[int(m.group(1))] = dict(S=int(m.group(2)), S4=int(m.group(3)), par=int(m.group(4)),
                list=m.group(5), lc=int(m.group(6)), lL=int(m.group(7)), wall=float(m.group(8)))
    return out
chk, rows = parse("check.log"), parse("rows.log")
cloud72 = int(re.search(r"^\s*72 (\d+) 3 1 ", open("handoff.md").read(), re.M).group(1))
check = {"rows": sorted(chk), "row72.S_equals_cloud": chk[72]["S"] == cloud72,
         **{f"row{m}.parity_equals_list": chk[m]["par"] == pi[m] % 2 for m in chk}}

listed = [m for m in sorted(rows) if m < len(pi)]
res = {"pi_list_rows": len(pi), "rows": len(rows), "first": min(rows), "last": max(rows),
       "rows_with_list": len(listed),
       "rows_match_list": sum(rows[m]["par"] == pi[m] % 2 for m in listed),
       "log_list_column_equals_recomputed": all(rows[m]["list"] == str(pi[m] % 2) for m in listed),
       "S_mod4_column_consistent": all(r["S"] % 4 == r["S4"] for r in rows.values()),
       "params_as_driver": all(r["lc"] == round(0.29 * m) and r["lL"] == round(0.415 * m) for m, r in rows.items())}
r93 = rows[93]
res.update({"row93.parity": r93["par"], "row93.S_mod4": r93["S4"], "row93.S_mod_2^64": str(r93["S"]),
            "row93.lc": r93["lc"], "row93.lL": r93["lL"]})
xs = sorted(rows); ys = [math.log2(rows[m]["wall"]) for m in xs]; mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
time = {"seconds_total": round(sum(r["wall"] for r in rows.values()), 1),
        "hours_total": round(sum(r["wall"] for r in rows.values()) / 3600, 2),
        "seconds_row92": rows[92]["wall"], "seconds_row93": r93["wall"],
        "log2_seconds_slope_per_row": round(slope, 3)}
out = {"src": src, "check": check, "rows": res, "meta": {"time": time}}
json.dump(out, open("read.json", "w"), indent=1)
print(json.dumps(out, indent=1))
