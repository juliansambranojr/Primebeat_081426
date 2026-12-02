import sys
from collections import defaultdict, Counter
pi=[int(l) for l in open(sys.argv[1]) if l.strip()]; R=len(pi)-1
P={(r,0):pi[r]-pi[r-1] for r in range(1,R+1)}
for d in range(1,R):
    for r in range(d+1,R+1): P[r,d]=P[r,d-1]-P[r-1,d-1]
pos=defaultdict(list)
for k,v in P.items():
    if abs(v)>=50: pos[abs(v)].append(k)
off=Counter(); ex=defaultdict(list)
for v,ks in pos.items():
    if len(ks)>1:
        for i in range(len(ks)):
            for j in range(i+1,len(ks)):
                (a,b),(c,d)=sorted([ks[i],ks[j]]); o=(c-a,d-b); off[o]+=1; ex[o].append((v,(a,b),(c,d)))
print("repeated |values|>=50:",sum(1 for ks in pos.values() if len(ks)>1))
for o,n in off.most_common(8): print(o,n,ex[o][:4])
