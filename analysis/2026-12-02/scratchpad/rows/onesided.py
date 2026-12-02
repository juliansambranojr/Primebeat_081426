# EXPLORATORY. One-sided bound from the unsigned composite table: keep only the parts with least prime <= z.
import numpy as np, math
R=26; N=1<<R
lp=np.zeros(N+1,dtype=np.int32)
for i in range(2,N+1):
    if i*i>N: break
    if lp[i]==0: lp[i*i::i][lp[i*i::i]==0]=i
n=np.arange(N+1); lp[(lp==0)&(n>=2)]=n[(lp==0)&(n>=2)]
pi=int(((lp==n)&(n>=2)).sum())
for u in (2,3,4,6,8):
    z=int(N**(1/u))
    up=int((lp[2:]>z).sum())+int((((lp==n)&(n>=2))&(n<=z)).sum())
    print("z=N^(1/%d)=%d"%(u,z),"upper bound",up,"pi(N)",pi,"ratio",round(up/pi,4),"excess over sqrt(N)",round((up-pi)/N**.5,1))
