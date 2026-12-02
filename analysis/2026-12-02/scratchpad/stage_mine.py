import subprocess, sys
R = "/Users/juliansambrano/GitHub/Primebeat_081426"
def head(p): return subprocess.run(["git","-C",R,"show",f"HEAD:{p}"],capture_output=True,text=True,check=True).stdout
def work(p): return open(f"{R}/{p}").read()
def section(text, start, stop_prefix):
    L = text.splitlines(keepends=True)
    i = next(k for k,l in enumerate(L) if l.startswith(start))
    j = next(k for k in range(i+1,len(L)) if L[k].startswith(stop_prefix))
    return L, i, j
out = {}
# Stage3.lean
p = "lean_stage3/Stage3.lean"; h = head(p)
assert h.count("import Stage3.TableLower\n") == 1 and "TableLandauPi" not in h
out[p] = h.replace("import Stage3.TableLower\n", "import Stage3.TableLower\nimport Stage3.TableLandauPi\n")
# table_side.md
p = "lean_stage3/design/table_side.md"
W, wi, wj = section(work(p), "### B7.2.1 ", "### ")
H, hi, hj = section(head(p), "### B7.2.1 ", "### ")
assert H[hj].startswith("### B7.2.2") and W[wj].startswith("### B7.2.2")
out[p] = "".join(H[:hi] + W[wi:wj] + H[hj:])
# PINS.md
p = "PINS.md"
W, wi, wj = section(work(p), "### 2026-11-28 · block B7.2.1 ", "### ")
H = head(p).splitlines(keepends=True)
assert sum(l.startswith("### 2026-11-28 · block B7.2.1 ") for l in H) == 0
k = next(k for k,l in enumerate(H) if l.startswith("### 2026-11-28 · block B6.2a "))
out[p] = "".join(H[:k] + W[wi:wj] + H[k:])
for p, txt in out.items():
    sha = subprocess.run(["git","-C",R,"hash-object","-w","--stdin"],input=txt,capture_output=True,text=True,check=True).stdout.strip()
    mode = "100644"
    subprocess.run(["git","-C",R,"update-index","--cacheinfo",f"{mode},{sha},{p}"],check=True)
    print("staged", p, sha)
