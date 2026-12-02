# EXPLORATORY. The prime race on the 6k+-1 lattice from the composite table's parts (race_from_composites).
import numpy as np
R=26; N=1<<R
lp=np.zeros(N+1,dtype=np.int32)            # least prime factor
for i in range(2,N+1):
    if i*i>N: break
    if lp[i]==0: lp[i*i::i][lp[i*i::i]==0]=i
n=np.arange(N+1); lp[(lp==0)&(n>=2)]=n[(lp==0)&(n>=2)]
side=np.where(n%6==1,1,np.where(n%6==5,-1,0)).astype(np.int64)
isp=(lp==n)&(n>=2)
print("r race comp total-1 | check | sum|part| |sum part| sqrt(N) | parts")
for r in range(12,R+1,2):
    M=1<<r
    race=int(side[2:M+1][isp[2:M+1]].sum()); comp=int(side[2:M+1][~isp[2:M+1]].sum())
    tot=int(side[1:M+1].sum())-1
    # parts by least prime p<=sqrt(M): sum of side over composites with lp=p
    sel=(~isp[:M+1])&(n[:M+1]>=2)
    parts=np.bincount(lp[:M+1][sel],weights=side[:M+1][sel],minlength=int(M**.5)+2)
    sa=float(np.abs(parts).sum()); ss=float(parts.sum())
    print(r,race,comp,tot,"|",race+comp==tot,"|",round(sa,1),round(abs(ss),1),round(M**.5,1),"|",int((parts!=0).sum()))
# where the composite race sits: parts for the first primes at r=26
M=N; sel=(~isp)&(n>=2)
parts=np.bincount(lp[sel],weights=side[sel],minlength=int(M**.5)+2)
print("first parts p:part", [(p,int(parts[p])) for p in (5,7,11,13,17,19,23,29,31,37)])
sq=sum(1 for p in range(5,int(M**.5)+1) if isp[p]); print("prime squares up to N:",sq)
