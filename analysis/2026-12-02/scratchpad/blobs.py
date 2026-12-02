import subprocess, sys
def head(p): return subprocess.run(['git','show','HEAD:'+p],capture_output=True,text=True,check=True).stdout
def put(p, s):
    sha=subprocess.run(['git','hash-object','-w','--stdin'],input=s,capture_output=True,text=True,check=True).stdout.strip()
    mode=subprocess.run(['git','ls-files','-s','--',p],capture_output=True,text=True,check=True).stdout.split()[0]
    subprocess.run(['git','update-index','--cacheinfo',f'{mode},{sha},{p}'],check=True)
def edit(p, old, new):
    s=head(p); assert s.count(old)==1, (p, s.count(old)); put(p, s.replace(old,new))
edit('lean_stage3/Stage3.lean','import Stage3.TableLiPart\n','import Stage3.TableLiPart\nimport Stage3.TableMellinHolo\n')
H='### B7.2.8 A Mellin transform is holomorphic right of a point of integrability — '
edit('lean_stage3/design/table_side.md', H+'SKETCH\n', H+'PROVED (unit 0637: `TableMellinHolo.Mk_integrable`, `Mk_hasDerivAt`, `iteratedDeriv_Mk`, `Mk_real`, with `logpow_rpow_le`, `integrand_norm_le`, `Mk_differentiableOn`; first build clean)\n')
wt=open('lean_stage3/TRAPS.md').read()
b13=[l for l in wt.split('\n') if l.startswith('| B13 |')][0]
s=head('lean_stage3/TRAPS.md'); b12=[l for l in s.split('\n') if l.startswith('| B12 |')][0]
edit('lean_stage3/TRAPS.md', b12+'\n', b12+'\n'+b13+'\n')
print('blobs staged')
