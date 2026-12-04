"""Counts for unit 0714 and the size of the proved error at sample heights.

Reads the seven scratch files and run/build.log; evaluates RSFinal.errB (the error of zeta against the short
sum and its mirror, in the units of Hardy's function) with the same formula as the Lean definition.
Writes run/result.json.
"""
import json
import math
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
SCRATCH = HERE.parents[2] / "analysis" / "2026-12-03" / "scratchpad"
FILES = ["RSMellin", "RSOsc", "RSPieces", "RSLeft", "RSSum", "RSTotal", "RSFinal"]

out = {}
lines = thms = defs = sorries = 0
for f in FILES:
    text = (SCRATCH / f"{f}.lean").read_text()
    lines += text.count("\n")
    thms += len(re.findall(r"^theorem ", text, re.M))
    defs += len(re.findall(r"^def ", text, re.M))
    sorries += len(re.findall(r"\bsorry\b", text))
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

pi = math.pi


def nearB(c, x, k):
    return (x ** -0.5 * (12 * x / math.sqrt(c)) + (3 * x) ** -0.5 * (1 / (pi * (k - c / (3 * x))))
            + x ** -0.5 * (1 / (pi * k)))


def errB(t):
    c = t / (2 * pi)
    M = math.ceil(math.sqrt(c)) - 1
    x = M + 0.5
    A = math.floor(t) + 3 * M + 2.5
    ns = math.hypot(0.5, t)
    far = A ** -0.5 / pi + x ** -0.5 / pi + x ** -1.5 * (1 + 2 * c / x) / pi ** 2
    if M == 0:
        head = nearB(c, x, 1) + nearB(c, x, 2)
    else:
        head = (x ** -0.5 / pi + x ** -1.5 / (2 * pi ** 2) * (4 + 16 * c / x)
                + (M - 1) * 5 * x ** 0.5 / (2 * pi * c) + 3 * ns * A ** -1.5 / pi ** 2
                + M ** -0.5 + nearB(c, x, M) + nearB(c, x, M + 1) + nearB(c, x, M + 2))
    return x ** 0.5 / ns + head + far + A ** -0.5 / 12 + A ** -1.5 / 2


for name, t in [("t14", 14.134725), ("t1e3", 1e3), ("t1e6", 1e6), ("t1e10", 1e10), ("t1e16", 1e16)]:
    e = errB(t)
    out[f"errB_{name}"] = round(e, 3)
    out[f"scaled_{name}"] = round(e * (t / (2 * pi)) ** 0.25, 2)
out["gabcke_const"] = 0.127

(HERE / "result.json").write_text(json.dumps(out, indent=1) + "\n")
print(json.dumps(out, indent=1))
