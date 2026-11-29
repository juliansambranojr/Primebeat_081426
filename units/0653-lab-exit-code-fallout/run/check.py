"""Measure what the 2026-11-29 fixes changed: lab check on every unit, the test
suite, and check_refs.py, at two commits in throwaway worktrees.

before = 82792aaa (lab/__main__.py reports the exit code; nothing else fixed)
after  = ed99b52f (the units, baseline and tests fixed)

Writes fallout.json beside this file. Reads nothing outside the two worktrees
and the repo's git objects.
"""
import json, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[2]
COMMITS = {"before": "82792aaa", "after": "ed99b52f"}


def sh(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True)


def measure(tree):
    tree = pathlib.Path(tree)
    units = sorted(d.name for d in (tree / "units").iterdir() if d.is_dir())
    failing = [u for u in units
               if sh([sys.executable, "-m", "lab", "check", u], tree).returncode != 0]
    base_txt = (tree / "utilities" / "lab_check_baseline.txt").read_text()
    baselined = {l.split()[0].split("/")[-1] for l in base_txt.splitlines()
                 if l.startswith("units/")}
    refs = sh([sys.executable, "utilities/check_refs.py"], tree)
    refs_base = set((tree / "utilities" / "refs_baseline.txt").read_text().splitlines())
    broken = [l for l in refs.stdout.splitlines() if l.startswith("BROKEN")]
    py = sh([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider"], tree)
    tail = py.stdout.strip().splitlines()[-1]
    count = lambda w: int(m.group(1)) if (m := re.search(r"(\d+) " + w, tail)) else 0
    failed_tests = sorted(l.split()[1] for l in py.stdout.splitlines()
                          if l.startswith(("FAILED ", "ERROR ")))
    return {
        "units": len(units),
        "units_failing_check": len(failing),
        "units_failing_not_baselined": len([u for u in failing if u not in baselined]),
        "failing_units": failing,
        "refs_broken": len(broken),
        "refs_broken_not_baselined": len([b for b in broken if b not in refs_base]),
        "refs_exit": refs.returncode,
        "tests_passed": count("passed"),
        "tests_failed": count("failed"),
        "tests_errors": count("error"),
        "failed_tests": failed_tests,
        "pytest_summary": tail,
    }


out = {"commits": COMMITS}
for label, rev in COMMITS.items():
    with tempfile.TemporaryDirectory() as tmp:
        wt = pathlib.Path(tmp) / "wt"
        sh(["git", "worktree", "add", "--detach", str(wt), rev], REPO)
        try:
            out[label] = measure(wt)
        finally:
            sh(["git", "worktree", "remove", "--force", str(wt)], REPO)
(HERE / "fallout.json").write_text(json.dumps(out, indent=1) + "\n")
print(json.dumps({k: {kk: vv for kk, vv in v.items() if not isinstance(vv, list)}
                  for k, v in out.items() if k != "commits"}, indent=1))
