"""The results this unit reports are copied in as produced; this checks each copy against the file in the tree."""
import hashlib, json
pairs = {"O103_edge_excess_multibase.json": "../../../results/O103_edge_excess_multibase.json",
         "O103_edge_excess_multibase_power.json": "../../../results/O103_edge_excess_multibase_power.json",
         "O103_bases_design.json": "../../../analysis/2026-11-28/o103_bases/bases_design_output.json"}
h = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
out = {k: h(k) == h(v) for k, v in pairs.items()}
json.dump({"copies_match": out, "all_match": all(out.values())}, open("copies.json", "w"), indent=1); print(out)
