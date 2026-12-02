# Row averages (rows 10-17) of twisted_copies.json, per character: the row's own error, the far terms per copy,
# and their absolute sum per copy, in units of 2^(r/2).
import sys, json, statistics as S
d = json.load(open(sys.argv[1])); out = {}
for n, v in d.items():
    rows = [str(r) for r in range(10, 18)]
    out[n.replace(" ", "_")] = {"row": round(S.mean(v[r]["row_abs"] for r in rows), 3),
        **{f"far_{T}": round(S.mean(v[r][T]["far_abs_per_copy"] for r in rows), 3) for T in ("15", "63", "127")},
        **{f"abs_{T}": round(S.mean(v[r][T]["abs_sum_per_copy"] for r in rows), 2) for T in ("15", "63", "127")},
        "identity_gap": v["identity_gap"]}
json.dump(out, open(sys.argv[2], "w"), indent=1)
