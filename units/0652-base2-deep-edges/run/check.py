"""The results this unit reports are copied in as produced; this checks each copy against the file in the tree."""
import hashlib, json
pairs = {"O104_base2_deep.json": "../../../results/O104_base2_deep.json", "O104_power.json": "../../../results/O104_power.json",
         "O104_validation.json": "../../../results/O104_validation.json",
         "O104_asymptotic_check.json": "../../../analysis/2026-11-28/o104_base2_deep/asymptotic_check_output.json"}
h = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
out = {k: h(k) == h(v) for k, v in pairs.items()}
json.dump({"copies_match": out, "all_match": all(out.values())}, open("copies.json", "w"), indent=1); print(out)
