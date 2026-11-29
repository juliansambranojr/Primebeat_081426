"""Run the kernel's ConeCheck.lean: direct users of six Mathlib nonvanishing and product lemmas inside the
chain of TableClose.rh_of_table_region, and the cone of LFunction_ne_zero_of_one_le_re by package root.

argv: <out stem>.  Writes <out stem>.json beside this script.
"""
import hashlib, json, os, re, subprocess, sys

KERNEL = os.path.normpath(os.path.join(os.getcwd(), "../../../analysis/2026-11-28/lean_rh"))
stem = sys.argv[1]
src = open(os.path.join(KERNEL, "ConeCheck.lean"), "rb").read()
r = subprocess.run(["lake", "env", "lean", "ConeCheck.lean"], cwd=KERNEL, capture_output=True, text=True)
print(r.stdout, r.stderr)
text = " ".join(r.stdout.split())
out = {"sha256": hashlib.sha256(src).hexdigest(), "lean_exit": r.returncode,
       "errors": r.stdout.count(": error"), "direct_users": {}, "cone": {}}
for name, n, body in re.findall(r"([\w.]+) used directly by (\d+): #?\[([^\]]*)\]", text):
    out["direct_users"][name] = {"count": int(n), "users": [s.strip() for s in body.split(",") if s.strip()]}
m = re.search(r"cone of ([\w.]+): (\d+) constants; by package root: \[([^\]]*)\]", text)
if m:
    out["cone"]["target"] = m.group(1)
    out["cone"]["size"] = int(m.group(2))
    out["cone"]["by_root"] = {k: int(v) for k, v in re.findall(r"\((\w+), (\d+)\)", m.group(3))}
json.dump(out, open(stem + ".json", "w"), indent=2)
sys.exit(0 if r.returncode == 0 and out["cone"] else 1)
