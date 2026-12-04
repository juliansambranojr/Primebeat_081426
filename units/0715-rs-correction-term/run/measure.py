"""Counts for unit 0715.

Reads the ten scratch files and run/build.log. Writes run/result.json.
"""
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
SCRATCH = HERE.parents[2] / "analysis" / "2026-12-03" / "scratchpad"
FILES = ["RSCLine", "RSCMordell", "RSCZeta", "RSCRect", "RSCCancel", "RSCSaddle", "RSCMoment",
         "RSCSecond", "RSCPhase", "RSCFinal2"]

out = {}
lines = thms = defs = sorries = 0
for f in FILES:
    text = (SCRATCH / f"{f}.lean").read_text()
    lines += text.count("\n")
    thms += len(re.findall(r"^theorem ", text, re.M))
    defs += len(re.findall(r"^def ", text, re.M))
    sorries += len(re.findall(r"^\s*sorry\b|:= sorry|by sorry", text, re.M))
out["files"] = len(FILES)
out["lines"] = lines
out["theorems"] = thms
out["defs"] = defs
out["sorries"] = sorries

log = (HERE / "build.log").read_text()
out["build_errors"] = len(re.findall(r"error", log))
out["axiom_prints"] = len(re.findall(r"depends on axioms", log))
out["nonstandard_axiom_prints"] = len(
    [l for l in log.splitlines()
     if "depends on axioms" in l and not l.rstrip().endswith("[propext, Classical.choice, Quot.sound]")])
(HERE / "result.json").write_text(json.dumps(out, indent=1) + "\n")
print(out)
