# Patch #guard_msgs axiom pins from a lake log: only where the generated list is within the three standard axioms.
import re, sys, json
log, root, out = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(log, encoding='utf-8').read()
pat = re.compile(r"error: (census25/\S+\.lean):(\d+):0: ❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- (info: .*)\n\+ (info: .*)\n")
std = {"propext", "Classical.choice", "Quot.sound"}
done = []
for f, ln, old, new in pat.findall(txt):
    ax = set(re.search(r"\[(.*)\]", new).group(1).replace(" ", "").split(","))
    if not ax <= std: print("SKIP nonstandard", f, ln, new); continue
    s = open(f"{root}/{f}", encoding='utf-8').read()
    o = old[len("info: "):]; n = new[len("info: "):]
    if s.count(o) != 1: print("SKIP not unique", f, o); continue
    open(f"{root}/{f}", 'w', encoding='utf-8').write(s.replace(o, n)); done.append({"file": f, "line": int(ln), "old": o, "new": n})
json.dump(done, open(out, 'a'), indent=1); print(len(done), "patched")
