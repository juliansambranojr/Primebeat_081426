# EXPLORATORY. Each window W_j of the sided Moebius sum against sqrt of its length, and against sqrt of its scale.
import numpy as np, math
R=26; NN=1<<R
mu=np.ones(NN+1,dtype=np.int8); gpf=np.ones(NN+1,dtype=np.int32)
isc=np.zeros(NN+1,dtype=bool)
for p in range(2,NN+1):
    if not isc[p]:
        isc[2*p::p]=True
        mu[p::p]*=-1; gpf[p::p]=p
        if p*p<=NN: mu[p*p::p*p]=0
n=np.arange(NN+1)
side=np.where(n%6==1,1,np.where(n%6==5,-1,0)).astype(np.int64)
for r in (20,22,24,26):
    N=1<<r; z=math.isqrt(N)
    w=(mu[:N+1].astype(np.int64)*side[:N+1]); w[gpf[:N+1]>z]=0; w[0]=0
    cs=np.cumsum(w)
    J=z//3
    rows=[]; sumlen=0.0; sumscale=0.0; tail=0; head=0
    j=0
    while 6*j+1<=N:
        a=N//(6*j+5); b=N//(6*j+1); W=int(cs[b]-cs[a])
        if j<=J:
            L=b-a; rows.append((abs(W)/math.sqrt(max(L,1)), j, W, L)); head+=abs(W)
            sumlen+=math.sqrt(L); sumscale+=math.sqrt(b)
        else: tail+=abs(W)
        j+=1
    rows.sort(reverse=True)
    print("r",r,"sqrtN",z,"| windows j<=sqrtN/3:",J+1,"| max |W|/sqrt(len):",round(rows[0][0],3),"at j,W,len",rows[0][1:],
          "| W_0,len_0:",[(x[2],x[3]) for x in rows if x[1]==0][0])
    print("   head sum|W|",head,"tail sum|W|",tail,"| sum sqrt(len)",round(sumlen),"| sum sqrt(scale)",round(sumscale),"| N^(2/3)",round(N**(2/3)))
