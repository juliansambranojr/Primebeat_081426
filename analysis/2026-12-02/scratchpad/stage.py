import subprocess
def head(p): return subprocess.run(["git","show","HEAD:"+p],capture_output=True,text=True,check=True).stdout
def put(p, s):
    sha = subprocess.run(["git","hash-object","-w","--stdin"],input=s,capture_output=True,text=True,check=True).stdout.strip()
    subprocess.run(["git","update-index","--cacheinfo","100644,%s,%s"%(sha,p)],check=True)
    print(p, sha)
# Stage3.lean: my import line after TablePiR
p="lean_stage3/Stage3.lean"; s=head(p)
a="import Stage3.TablePiR\n"; assert s.count(a)==1 and "TableFinMellin" not in s
put(p, s.replace(a, a+"import Stage3.TableFinMellin\n"))
# table_side.md: my heading line
p="lean_stage3/design/table_side.md"; s=head(p)
old="### B7.2.5 A Mellin integral over a finite range is entire — SKETCH\n"; assert s.count(old)==1
wt=open(p,encoding="utf-8").read()
new=[l+"\n" for l in wt.split("\n") if l.startswith("### B7.2.5 ")]; assert len(new)==1 and "PROVED" in new[0]
put(p, s.replace(old,new[0]))
# TRAPS.md: my row 153
p="lean_stage3/TRAPS.md"; s=head(p)
wt=open(p,encoding="utf-8").read()
row=[l for l in wt.split("\n") if l.startswith("| 153 |")]; assert len(row)==1 and "| 153 |" not in s
anchor="(unit 0632) |\n\n## Bench and gate traps"; assert s.count(anchor)==1
put(p, s.replace(anchor, "(unit 0632) |\n"+row[0]+"\n\n## Bench and gate traps"))
