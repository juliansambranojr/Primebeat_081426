# EXPLORATORY. Size of the cell integer Q_c(N) = prod of least primes of n<=N in class c mod 48.
import numpy as np
R=26; N=1<<R
lp=np.zeros(N+1,dtype=np.int32)
for i in range(2,N+1):
    if i*i>N: break
    if lp[i]==0: lp[i*i::i][lp[i*i::i]==0]=i
n=np.arange(N+1); lp[(lp==0)&(n>=2)]=n[(lp==0)&(n>=2)]
lg=np.zeros(N+1); lg[2:]=np.log(lp[2:])
isp=(lp==n)&(n>=2)
units=[c for c in range(48) if c%2 and c%3]
for r in (20,22,24,26):
    M=1<<r; cls=n[:M+1]%48
    tot=np.bincount(cls,weights=lg[:M+1],minlength=48)[units]
    th=np.bincount(cls,weights=lg[:M+1]*isp[:M+1],minlength=48)[units]
    co=tot-th
    h=M**.5
    print("r",r,"sqrt",round(h,1))
    print("  logQ_c - mean  :",[int(round(x)) for x in tot-tot.mean()])
    print("  theta_c - mean :",[int(round(x)) for x in th-th.mean()])
    print("  comp_c - mean  :",[int(round(x)) for x in co-co.mean()])
    print("  max|dev|/sqrt  : logQ",round(float(np.abs(tot-tot.mean()).max()/h),3),"theta",round(float(np.abs(th-th.mean()).max()/h),3),"comp",round(float(np.abs(co-co.mean()).max()/h),3))
print("units",units)
