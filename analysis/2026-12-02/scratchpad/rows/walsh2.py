# EXPLORATORY. Which Walsh coefficient of a row's primes is the largest, and does it keep one sign across rows?
import numpy as np
def sieve(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return s
R=24; S=sieve(2**R)
def fwht(a):
    a=a.astype(np.int64).copy(); h=1; n=len(a)
    while h<n:
        a=a.reshape(-1,2*h); x=a[:,:h].copy(); y=a[:,h:].copy(); a[:,:h]=x+y; a[:,h:]=x-y; a=a.reshape(-1); h*=2
    return a
print("r | N(r) | largest |F(t)| over even t>0: t in binary, F | F(all bits but the lowest) | that over N^0.7925")
for r in range(8,R+1):
    lo=2**(r-1); F=fwht(S[lo:2*lo].astype(np.int64)); t=np.arange(lo)
    m=(t%2==0)&(t>0); i=t[m][np.argmax(np.abs(F[m]))]
    allb=lo-2   # bits 1..r-2 set, lowest clear
    print(r,"|",F[0],"|",format(int(i),'b').zfill(r-1),int(F[i]),"|",int(F[allb]),"| %.3f"%(F[allb]/F[0]**0.7925))
