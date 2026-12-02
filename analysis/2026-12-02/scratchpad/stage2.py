import subprocess
def head(p): return subprocess.run(["git","show","HEAD:"+p],capture_output=True,text=True,check=True).stdout
def put(p, s):
    sha = subprocess.run(["git","hash-object","-w","--stdin"],input=s,capture_output=True,text=True,check=True).stdout.strip()
    subprocess.run(["git","update-index","--cacheinfo","100644,%s,%s"%(sha,p)],check=True)
    print(p, sha)
p="lean_stage3/TRAPS.md"; s=head(p)
wt=open(p,encoding="utf-8").read()
row=[l for l in wt.split("\n") if l.startswith("| 153 |")]; assert len(row)==1 and "| 153 |" not in s
anchor="(unit 0632) |\n\n## Bench and gate traps"; assert s.count(anchor)==1
put(p, s.replace(anchor, "(unit 0632) |\n"+row[0]+"\n\n## Bench and gate traps"))
