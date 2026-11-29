"""Run the kernel's DepsCheck.lean and record, for each probe, whether rh_of_table_region reaches it.

argv: <out stem>.  Writes <out stem>.json beside this script.
"""
import hashlib, json, os, re, subprocess, sys

KERNEL = os.path.normpath(os.path.join(os.getcwd(), "../../../analysis/2026-11-28/lean_rh"))
stem = sys.argv[1]
src = open(os.path.join(KERNEL, "DepsCheck.lean"), "rb").read()
r = subprocess.run(["lake", "env", "lean", "DepsCheck.lean"], cwd=KERNEL, capture_output=True, text=True)
print(r.stdout, r.stderr)
out = {"sha256": hashlib.sha256(src).hexdigest(), "lean_exit": r.returncode, "probes": {}, "paths": {}}
m = re.search(r"constants reached: (\d+)", r.stdout)
out["constants_reached"] = int(m.group(1)) if m else None
for name, state in re.findall(r"^([\w.]+): (reached|not reached|absent)$", r.stdout, flags=re.M):
    out["probes"][name] = {"reached": 1, "not reached": 0, "absent": -1}[state]
for name, body in re.findall(r"^([\w.]+):\n  \[(.*?)\]", r.stdout, flags=re.M | re.S):
    out["paths"][name] = [s.strip() for s in body.split(",") if s.strip()]
json.dump(out, open(stem + ".json", "w"), indent=2)
sys.exit(r.returncode)
