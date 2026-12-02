# EXPLORATORY. Delta(a,w) = gcd of the (a-w)-minors of U*diag(1..a)*V for unimodular U, V.
# With U, V from the Pascal matrix P (lower triangular binomials), its inverse and transposes:
# how small is the smallest nonzero minor, against Delta and against the smallest subset product (a-w)! ?
from itertools import combinations
from math import comb, gcd, factorial, log
def det(M):
    n=len(M); M=[r[:] for r in M]; s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for r in range(k+1,n):
                if M[r][k]: M[k],M[r]=M[r],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def delta(a,w):
    d=1
    for p in range(2,a+1):
        if all(p%q for q in range(2,int(p**.5)+1)):
            q=p
            while q<=a: d*=p**max(a//q-w,0); q*=p
    return d
print("a w Delta (a-w)! | per pair (U,V): smallest nonzero |minor|, and how many minors equal +-Delta")
for a,w in [(7,2),(8,2),(8,3),(9,3),(10,3)]:
    P=[[comb(i,j) for j in range(a)] for i in range(a)]
    Pi=[[(-1)**((i-j)%2)*comb(i,j) for j in range(a)] for i in range(a)]
    D=[[ (i+1) if i==j else 0 for j in range(a)] for i in range(a)]
    mats={"P":P,"Pinv":Pi,"Pt":T(P),"Pinvt":T(Pi)}
    Dl=delta(a,w); out=[]
    idx=list(combinations(range(a),a-w))
    for un,vn in [("P","Pinv"),("P","Pt"),("Pinv","Pt"),("P","P"),("Pt","P"),("Pinvt","P"),("Pt","Pinv")]:
        M=mul(mul(mats[un],D),mats[vn])
        g=0; best=None; hit=0
        for R in idx:
            sub=[M[r] for r in R]
            for C in idx:
                m=abs(det([[row[c] for c in C] for row in sub]))
                if m:
                    g=gcd(g,m)
                    if best is None or m<best: best=m
                    if m==Dl: hit+=1
        out.append(f"{un}*D*{vn}: min={best} hits={hit} gcd_ok={g==Dl}")
    print(a,w,Dl,factorial(a-w),"|"," ; ".join(out))
