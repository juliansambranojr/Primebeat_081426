#!/bin/bash
# Stage only unit 0639's lines under .git/stage-lock and commit.
set -u
cd /Users/juliansambrano/GitHub/Primebeat_081426 || exit 1
until mkdir .git/stage-lock 2>/dev/null; do sleep 2; done
trap 'rmdir .git/stage-lock' EXIT
if ! git diff --cached --quiet; then
  echo "index not clean; someone has staged work:"; git diff --cached --stat; exit 1
fi
git add lean_stage3/Stage3/TableLandauLemma.lean units/0639-table-landau-lemma \
  lean_stage3/LOOP.md lean_stage3/TRAPS.md lean_stage3/design/table_side.md || exit 1
python3 - <<'EOF' || exit 1
import subprocess
def head(p): return subprocess.run(['git','show','HEAD:'+p],capture_output=True,check=True).stdout.decode()
def stage(p,s):
    h=subprocess.run(['git','hash-object','-w','--stdin'],input=s.encode(),capture_output=True,check=True).stdout.decode().strip()
    subprocess.run(['git','update-index','--cacheinfo','100644,%s,%s'%(h,p)],check=True)
p='lean_stage3/Stage3.lean'
s=head(p); old='import Stage3.TableHMellin\n'
assert s.count(old)==1
stage(p,s.replace(old,old+'import Stage3.TableLandauLemma\n'))
p='PINS.md'
s=head(p)
i=s.index("### 2026-11-28 · block B7.2.9 of")
old="                under `.git/stage-lock` only its own lines of shared files.\n"
k=s.index(old,i)
assert k < s.index("    DEPENDS     B7.2.8 (`TableMellinHolo`) committed.",i)
new=("                under `.git/stage-lock` only its own lines of shared files. The block lists\n"
"                P6 (`DifferentiableOn ℂ F`) on `iteratedDeriv_eq_Mk` and its proof never uses\n"
"                it; the module drops it there (TRAPS row 20) and keeps it on `landau_extend`.\n"
"                The block's Proof line names `integral_mul_left`; Mathlib at the pin has\n"
"                `integral_const_mul` (builder, unit 0639).\n")
stage(p,s[:k]+new+s[k+len(old):])
EOF
git diff --cached --stat
git diff --cached PINS.md lean_stage3/Stage3.lean | grep '^[-+]'
git commit -q -F /private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/msg639.txt
rc=$?
echo "commit rc=$rc"
if [ $rc -ne 0 ]; then git reset -q -- lean_stage3/Stage3/TableLandauLemma.lean units/0639-table-landau-lemma lean_stage3/LOOP.md lean_stage3/TRAPS.md lean_stage3/design/table_side.md lean_stage3/Stage3.lean PINS.md; echo "unstaged mine"; fi
git log -1 --format='%h %s' | cut -c1-200
exit $rc
