import sys
pi=[int(x) for x in open(sys.argv[1])]
R=len(pi)-1
row=[0]+[pi[m]-pi[m-1] for m in range(1,R+1)]
T={}
for r in range(R+1): T[(r,0)]=row[r]
for d in range(1,R+1):
    for r in range(d,R+1): T[(r,d)]=T[(r,d-1)]-T[(r-1,d-1)]
sg=lambda x:(x>0)-(x<0)
same=opp=edge=0; zeros=[]; oppcells=[]
for r in range(2,R+1):
    for d in range(1,r):
        if T[(r,d)]==0: zeros.append((r,d))
        if r>=6*d+74: continue
        if d+1>=r or d>=r-1: edge+=1; continue
        a,c=sg(T[(r-1,d)]),sg(T[(r,d+1)])
        if a!=0 and a==c: same+=1
        else: opp+=1; oppcells.append((r,d))
print("zeros",zeros)
print("corner cells: parents same sign",same,"parents differ or zero",opp,"edge",edge)
for z in zeros: print(z,"parents",T[(z[0]-1,z[1])],T[(z[0],z[1]+1)])
import collections
per=collections.Counter(d for r,d in oppcells)
print("boundary cells per depth (d:count) first 15:",sorted(per.items())[:15])
print("max per depth",max(per.values()),"depths",len(per))
# polynomial rows: Pascal holds, zero everywhere past depth 2
P={(r,0):r*r for r in range(30)}
for d in range(1,30):
    for r in range(d,30): P[(r,d)]=P[(r,d-1)]-P[(r-1,d-1)]
print("rows m^2: nonzero cells at depth>=3:",sum(1 for (r,d),v in P.items() if d>=3 and v!=0))
