"""Apply mechanical warning fixes from warns.json to the port's files.

usage: fixwarns.py <warns.json> <project root>
Each edit checks the text at the reported line:col before changing it; a mismatch is skipped and listed.
Never touches files under src/ (the RH proof's package).
"""
import json, re, sys, os, collections

ws = json.load(open(sys.argv[1])); root = sys.argv[2]
ident = re.compile(r"[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏ᵉc-ᵙf₀-₉'!?.0-9]+")
edits = collections.defaultdict(list)   # file -> [(line, col, kind, payload)]
skipped = []

for w in ws:
    f, L, C, m = w['file'], w['line'], w['col'], w['msg']
    if f.startswith('src/'):
        continue
    first = m.split('\n')[0]
    d = re.match(r"`([^`]+)` has been deprecated: Use `([^`]+)` instead", first)
    if d and 'different type' not in m:
        edits[f].append((L, C, 'rename', (d.group(1), d.group(2)))); continue
    if first.startswith('`push_neg` has been deprecated'):
        edits[f].append((L, C, 'replace', ('push_neg', 'push Not'))); continue
    if first.startswith("'Mathlib.Data.Nat.SuccPred' has been deprecated"):
        edits[f].append((L, C, 'line', ('import Mathlib.Data.Nat.SuccPred', 'import Mathlib.Order.SuccPred.Nat'))); continue
    if first.startswith('Try this:'):
        sug = m.split('\n')[1].strip()
        if sug in ('haveI̵', 'letI̵'):
            old = sug[:-1]; edits[f].append((L, C, 'replace', (old, old[:-1]))); continue
    if first.startswith('This simp argument is unused:'):
        arg = m.split('\n')[1].strip(); edits[f].append((L, C, 'simparg', arg)); continue
    v = re.match(r"Variable name `([^`]+)` is not explicitly referenced", first)
    if v:
        edits[f].append((L, C, 'replace', (v.group(1), '_' + v.group(1)))); continue
    if first == 'Unused tactic linter: `try` can be removed.':
        edits[f].append((L, C, 'replace', ('try ', ''))); continue
    if first == 'Unused tactic linter: `all_goals` can be removed.':
        edits[f].append((L, C, 'replace', ('all_goals ', ''))); continue
    if first == 'Unused tactic linter: `any_goals` can be replaced with `all_goals`.':
        edits[f].append((L, C, 'replace', ('any_goals', 'all_goals'))); continue
    if first == 'Unused tactic linter: `<;>` can be replaced with `;`.':
        edits[f].append((L, C, 'replace', ('<;>', ';'))); continue
    t = re.match(r"Unused tactic linter: there are no goals left for `(try [a-z_]+)`\.", first)
    if t:
        edits[f].append((L, C, 'dropline', t.group(1))); continue
    if first == '`push Not` made no progress on the goal':
        edits[f].append((L, C, 'contra', None)); continue
    skipped.append((f, L, C, first[:90]))

done = 0
for f, es in edits.items():
    p = os.path.join(root, f); lines = open(p, encoding='utf-8').read().split('\n')
    for L, C, kind, pay in sorted(set((e[0], e[1], e[2], json.dumps(e[3])) for e in es), key=lambda e: (-e[0], -e[1])):
        pay = json.loads(pay); s = lines[L - 1]; ok = False
        if kind == 'rename':
            a, b = pay; mt = ident.match(s, C)
            tok = mt.group(0) if mt else ''
            tok = tok.rstrip('.')
            al, bl = a.split('.'), b.split('.')
            if tok == a:
                new = b; ok = True
            elif tok and tok.split('.')[-1] == al[-1] and (al[:-1] == bl[:-1] or len(tok.split('.')) == 1 or tok.split('.')[-2:] == al[-2:]):
                k = len(tok.split('.'))
                if tok.split('.') == al[-k:]:
                    new = '.'.join(bl[-k:]) if len(bl) >= k else b; ok = True
                else:  # dot notation on a value: h.nnnorm
                    new = '.'.join(tok.split('.')[:-1] + [bl[-1]]); ok = True
            if ok:
                lines[L - 1] = s[:C] + new + s[C + len(tok):]
        elif kind == 'replace':
            a, b = pay
            if s[C:C + len(a)] == a:
                lines[L - 1] = s[:C] + b + s[C + len(a):]; ok = True
        elif kind == 'line':
            a, b = pay
            if s.strip() == a:
                lines[L - 1] = b; ok = True
        elif kind == 'simparg':
            arg = pay
            if s[C:C + len(arg)] == arg:
                before, after = s[:C], s[C + len(arg):]
                if after.startswith(', '):
                    lines[L - 1] = before + after[2:]; ok = True
                elif before.endswith(', '):
                    lines[L - 1] = before[:-2] + after; ok = True
                elif before.endswith('[') and after.startswith(']'):
                    lines[L - 1] = before[:-1].rstrip() + after[1:]; ok = True
        elif kind == 'dropline':
            if s[C:].rstrip() == pay and s[:C].strip() == '':
                lines[L - 1] = None; ok = True
        elif kind == 'contra':
            i = s.find('contrapose!', 0)
            if i >= 0 and s.count('contrapose!') == 1:
                lines[L - 1] = s.replace('contrapose!', 'contrapose', 1); ok = True
        if ok:
            done += 1
        else:
            skipped.append((f, L, C, f'{kind} {pay} | {s.strip()[:80]}'))
    open(p, 'w', encoding='utf-8').write('\n'.join(x for x in lines if x is not None))

print('applied', done)
print('skipped', len(skipped))
for s in skipped:
    print('  ', *s)
