# EXPLORATORY. The mechanism of the spin chain carried to the table: each row r is one level of the binary tree
# of the integers, n in [2^(r-1), 2^r), indexed by its r-1 low bits. f = prime indicator on that level.
# Walsh coefficients F(t) = sum_n f(n) (-1)^(bits(n).t). F(0) is the row count N(r).
# Question: is there a sign law for F(t), t != 0, and how big are they against sqrt(row)?
import numpy as np
def sieve(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return s
R=22; S=sieve(2**R)
def fwht(a):
    a=a.astype(np.int64).copy(); h=1; n=len(a)
    while h<n:
        a=a.reshape(-1,2*h); x=a[:,:h].copy(); y=a[:,h:].copy(); a[:,:h]=x+y; a[:,h:]=x-y; a=a.reshape(-1); h*=2
    return a
print("r  N(r)  [t=1: low bit]  share_pos(t odd, t>1)  max|F|/sqrt(2^(r-1)) over t even>0   over t odd>1   rms_even/sqrt(N)  rms_odd/sqrt(N)")
for r in range(8,R+1):
    lo=2**(r-1); f=S[lo:2*lo].astype(np.int64); F=fwht(f)
    N=F[0]; t=np.arange(lo)
    ev=F[(t%2==0)&(t>0)]; od=F[(t%2==1)&(t>1)]
    print(r,N,F[1], "%.4f"%np.mean(od>0), "%.3f"%(np.abs(ev).max()/lo**.5), "%.3f"%(np.abs(od).max()/lo**.5), "%.3f"%(np.sqrt(np.mean(ev.astype(float)**2))/N**.5), "%.3f"%(np.sqrt(np.mean(od.astype(float)**2))/N**.5))
# the top bit: t = 2^(r-2) splits the row into its lower and upper half
print("top-bit coefficient F(2^(r-2)) = primes in lower half minus upper half, over sqrt(2^(r-1)):")
print(" ".join("%d:%.2f"%(r,(S[2**(r-1):3*2**(r-2)].sum()-S[3*2**(r-2):2**r].sum())/2**((r-1)/2)) for r in range(8,R+1)))
