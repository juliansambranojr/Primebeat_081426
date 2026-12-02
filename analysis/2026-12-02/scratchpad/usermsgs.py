import json,sys,re
p=sys.argv[1]
out=[]
for line in open(p,errors='replace'):
    try: o=json.loads(line)
    except Exception: continue
    if o.get('type')!='user': continue
    m=o.get('message',{}); c=m.get('content')
    if isinstance(c,list):
        c=' '.join(x.get('text','') for x in c if isinstance(x,dict) and x.get('type')=='text')
    if not isinstance(c,str) or not c.strip(): continue
    if c.startswith('This session is being continued') or '<system-reminder>' in c[:40] or '<task-notification' in c[:40]: continue
    ts=o.get('timestamp','')
    if ts>='2026-12-02' and re.search(r'6k|lattice|composite|rate of change|angle|scaffold|weight|table',c,re.I):
        out.append((ts,c[:900]))
for ts,c in out[-40:]:
    print('==',ts); print(c)
