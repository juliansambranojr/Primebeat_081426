import re, os, sys
root = sys.argv[1]; start = sys.argv[2]
seen = {}; order = []
def visit(m):
    if m in seen: return
    seen[m] = 'visiting'
    p = os.path.join(root, m.replace('.', '/') + '.lean')
    deps = []
    for line in open(p):
        mm = re.match(r'\s*import\s+(Stage3\.\S+)', line)
        if mm: deps.append(mm.group(1))
    for d in deps: visit(d)
    seen[m] = 'done'; order.append(m)
visit(start)
for m in order: print(m)
