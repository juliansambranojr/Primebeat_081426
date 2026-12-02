# EXPLORATORY. race_as_rounding with c = 1: the prime race above sqrt(N) as windows of the sided Moebius sum.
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
isp=~isc; isp[:2]=False
print("r | race(sqrtN,N]+1 | sum W_j | sum|W_j| | sqrt(N) | sum|W|/sqrt | sum|W|/(sqrt*ln N) | windows")
for r in range(14,R+1,2):
    N=1<<r; z=math.isqrt(N)
    w=(mu[:N+1].astype(np.int64)*side[:N+1]); w[gpf[:N+1]>z]=0; w[0]=0
    cs=np.cumsum(w)
    lhs=int(side[z+1:N+1][isp[z+1:N+1]].sum())+1
    tot=0; ab=0; cnt=0
    j=0
    while 6*j+1<=N:
        a=N//(6*j+5); b=N//(6*j+1)
        W=int(cs[b]-cs[a]); tot+=W; ab+=abs(W); cnt+= (W!=0); j+=1
    s=N**.5
    print(r,"|",lhs,"|",tot,"|",ab,"|",round(s,1),"|",round(ab/s,3),"|",round(ab/(s*math.log(N)),4),"|",cnt)
