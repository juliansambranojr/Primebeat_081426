# Read the TuringRun600 build on the Mac: the build output, the module logs, the axiom pins and the
# fresh #print axioms, the theorem heights, the generator's output against the committed one, and the
# generated files as they sit untracked in the tree.
import json, re, subprocess, sys, pathlib, hashlib
from fractions import Fraction
root = pathlib.Path(sys.argv[1]); st = root / "lean_stage3" / "Stage3"

lines = open("build_tr600.out").read().splitlines()
steps = [re.match(r"^(\S+) (ok|FAIL \d+) (\d+)s$", l) for l in lines]
steps = [m for m in steps if m]
new = [m for m in steps if m.group(1).startswith("TuringRun600")]
old = [m for m in steps if m.group(1).startswith("TuringRun") and not m.group(1).startswith("TuringRun600")]
tot = next((int(re.search(r"\d+", l).group()) for l in lines if l.startswith("built in")), None)
sorry = set()
for p in sorted(pathlib.Path("logs").glob("*.log")):
    for m in re.finditer(r"warning: (\S+):(\d+):\d+: declaration uses `sorry`", p.read_text()):
        sorry.add(f"{m.group(1)}:{m.group(2)}")
build = {"steps": len(steps), "ok": sum(m.group(2) == "ok" for m in steps),
         "failed": [m.group(1) for m in steps if m.group(2) != "ok"],
         "exit_line": next((l for l in lines if l.startswith("EXIT")), None),
         "seconds": tot, "deps_seconds": next(int(m.group(3)) for m in steps if m.group(1) == "deps"),
         "old_run_modules": len(old), "new_run_modules": len(new),
         "new_run_seconds": sum(int(m.group(3)) for m in new),
         "new_run_max_module_seconds": max(int(m.group(3)) for m in new),
         "sorry_warnings": sorted(sorry),
         "sorry_files": sorted({s.rsplit(":", 1)[0] for s in sorry})}
json.dump(build, open("build.json", "w"), indent=1)

pins = {}
for f in ["TuringRun600.lean", "TuringRun.lean"]:
    t = (st / f).read_text()
    for m in re.finditer(r"/-- info: '([^']+)' depends on axioms: \[([^\]]*)\] -/\s*#guard_msgs in\s*#print axioms (\S+)", t):
        pins[m.group(1)] = m.group(2)
fresh = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", open("ax600.out").read(), re.M))
def height(f, name):
    m = re.search(rf"theorem {name} : ∀ T ≤ \((\d+)/(\d+) : ℝ\)", (st / f).read_text())
    return float(Fraction(int(m.group(1)), int(m.group(2))))
t600 = (st / "TuringRun600.lean").read_text()
ax = {"pins": pins, "fresh": fresh,
      "fresh_match_pins": all(pins.get(k) == v for k, v in fresh.items()) and len(fresh) == 2,
      "height_new": height("TuringRun600.lean", "rh_up_to_600"),
      "height_old": height("TuringRun.lean", "rh_up_to"),
      "points_below": int(re.search(r"tBelow\.length = (\d+)", t600).group(1)),
      "points_above": int(re.search(r"sAbove\.length = (\d+)", t600).group(1))}
json.dump(ax, open("ax.json", "w"), indent=1)

def body(text):
    return [l for l in text.splitlines() if l.strip() and not re.match(r"^(real|user|sys)\s", l)
            and not re.search(r"\d+\.\d+s user .* total$", l)]
a = body((root / "lean_stage3" / "checks" / "turingrun600" / "gen_turingrun600.out").read_text())
b = body(open("gen_turingrun600.mac.out").read())
files = sorted(st.glob("TuringRun600*.lean"))
tracked = subprocess.run(["git", "-C", str(root), "ls-files", "lean_stage3/Stage3/"], capture_output=True, text=True).stdout.split()
h = hashlib.sha256()
for p in files: h.update(p.name.encode() + b"\0" + p.read_bytes())
gen = {"lines_committed": len(a), "lines_mac": len(b), "lines_differ": sum(x != y for x, y in zip(a, b)) + abs(len(a) - len(b)),
       "files": len(files), "files_tracked": sum(f"lean_stage3/Stage3/{p.name}" in tracked for p in files),
       "files_sha256": h.hexdigest()}
json.dump(gen, open("gen.json", "w"), indent=1)
print(json.dumps({"build": build, "ax": ax, "gen": gen}, indent=1))
