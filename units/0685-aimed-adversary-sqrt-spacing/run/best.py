# The best gain per target row and direction, over the squeeze shares, from the aim2_*.json files of this run.
import json, glob
best = {"up": {}, "down": {}}
for f in sorted(glob.glob("aim2_R*_t*_k0_phi*_s*.json")):
    d = json.load(open(f)); a = d["args"]; Rt, phi, s = a[1], float(a[4]), int(a[5])
    side = "up" if s > 0 else "down"; g = d.get("gain") or 0
    cur = best[side].get(Rt)
    if cur is None or abs(g) > abs(cur["gain"]):
        best[side][Rt] = {"gain": g, "gain_over_sqrt": d.get("gain_over_sqrt") or 0.0, "phi": phi, "aimed": d.get("aimed") or 0,
                          "dev_t": d.get("dev_t"), "base_dev_t": d.get("base_dev_t"), "passes": d["passes"]}
up = [abs(v["gain_over_sqrt"]) for v in best["up"].values()]; dn = [abs(v["gain_over_sqrt"]) for v in best["down"].values()]
# the hand count's growth of the gain in sqrt units between two rows: x^(1/6) / ln x
pred = lambda r: 2 ** (r / 6) / (r * 0.6931471805599453)
best["summary"] = {"up_min": min(up), "up_max": max(up), "down_min": min(dn), "down_max": max(dn),
                   "pred_growth_14_22": round(pred(22) / pred(14), 2), "runs": len(glob.glob("aim2_R*_t*_k0_phi*_s*.json"))}
json.dump(best, open("best.json", "w"), indent=1)
print(json.dumps(best["summary"]))
