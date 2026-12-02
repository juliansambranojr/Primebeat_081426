import re, os, sys
root=sys.argv[1]; st=open(sys.argv[2]).read().split('\n')
miss=[l.split()[1] for l in st if l.startswith('MISS')]
deps={}
for m in miss:
    p=os.path.join(root, m.replace('.','/')+'.lean')
    deps[m]=[re.match(r'\s*import\s+(Stage3\.\S+)',l).group(1) for l in open(p) if re.match(r'\s*import\s+(Stage3\.\S+)',l)]
lvl={}
def L(m):
    if m not in deps: return -1
    if m in lvl: return lvl[m]
    lvl[m]=1+max([L(d) for d in deps[m]]+[-1]); return lvl[m]
for m in miss: L(m)
mx=max(lvl.values())
for i in range(mx+1): print(i, ' '.join(sorted(m for m in miss if lvl[m]==i)))
