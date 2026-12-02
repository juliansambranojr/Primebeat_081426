import sys
pi=[int(x) for x in open(sys.argv[1])]; R=len(pi)-1
row=[0]+[pi[m]-pi[m-1] for m in range(1,R+1)]
T={(r,0):row[r] for r in range(R+1)}
for d in range(1,R+1):
    for r in range(d,R+1): T[(r,d)]=T[(r,d-1)]-T[(r-1,d-1)]
print("window around (20,6): prime cell / composite cell = 2^(r-1-d) - prime")
for d in range(4,9):
    print(f"d={d}", "  ".join(f"r{r}:{T[(r,d)]}/{2**(r-1-d)-T[(r,d)]}" for r in range(18,23)))
print()
print("per depth: last negative row L, then the touch = positive cell after L with the smallest |cell|/2^(r-1-d)")
for d in range(1,31):
    neg=[r for r in range(d+1,R+1) if T[(r,d)]<0]
    L=max(neg) if neg else d
    cand=[(abs(T[(r,d)])/2**(r-1-d),r) for r in range(L+1,min(L+12,R+1))]
    q,r=min(cand)
    print(f"d={d:2d} L={L:2d} touch r={r:2d} cell={T[(r,d)]:>14d} share_of_2^(r-1-d)={q:.2e} r/d={r/d:.2f}")
