"""Parse a lake build log into unique warnings: file, line, col, full message."""
import re, sys, json
start = re.compile(r'^(warning|error|info): ([^ :]+\.lean):(\d+):(\d+): (.*)$')
stop = re.compile(r'^(warning|error|info|trace): |^[✔⚠✖ℹ] \[|^Build |^Some required|^EXIT|^- ')
out = {}; cur = None
for line in open(sys.argv[1], encoding='utf-8', errors='replace'):
    line = line.rstrip('\n')
    m = start.match(line)
    if m:
        if cur: out.setdefault((cur['file'], cur['line'], cur['col'], cur['msg'][:200]), cur)
        cur = None
        if m.group(1) == 'warning':
            cur = dict(file=m.group(2), line=int(m.group(3)), col=int(m.group(4)), msg=m.group(5))
        continue
    if stop.match(line):
        if cur: out.setdefault((cur['file'], cur['line'], cur['col'], cur['msg'][:200]), cur)
        cur = None; continue
    if cur is not None:
        cur['msg'] += '\n' + line
if cur: out.setdefault((cur['file'], cur['line'], cur['col'], cur['msg'][:200]), cur)
ws = sorted(out.values(), key=lambda w: (w['file'], w['line'], w['col']))
json.dump(ws, open(sys.argv[2], 'w'), ensure_ascii=False, indent=0)
print(len(ws), 'unique warnings')
