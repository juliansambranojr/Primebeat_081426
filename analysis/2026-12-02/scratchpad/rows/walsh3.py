# EXPLORATORY. Cause of the sign law. s(n) = sum of the binary digits of n above the lowest.
# Claim: the law comes from divisibility by 3. Since 2 = -1 mod 3, n mod 3 is the alternating digit sum.
# For a row [2^(r-1), 2^r):  A = sum over ALL n of (-1)^s(n),  M3 = the same over multiples of 3,
# P = over primes (the coefficient found), C = over composites prime to 6 (odd, not multiples of 3).
# Prediction 1 (exact): A = 0 over odd n and over even n separately, so over odd n:  P + C + M3odd = 0.
# Prediction 2: M3odd is +-3^k exactly.  Prediction 3: P / (-M3odd * N / #{odd n prime to 3}) is one constant.
import numpy as np
def sieve(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return s
R=24; S=sieve(2**R)
pc=np.zeros(2**R,dtype=np.int8)
for j in range(1,R): pc ^= ((np.arange(2**R)>>j)&1).astype(np.int8)
sg=1-2*pc.astype(np.int64)
print("r | N | P | M3odd | log3|M3odd| | C | P+C+M3odd | ratio P/(-M3odd*N/Nfree)")
for r in range(8,R+1):
    lo=2**(r-1); n=np.arange(lo,2*lo); s=sg[lo:2*lo]; odd=(n%2==1)
    P=int(s[S[lo:2*lo]].sum()); N=int(S[lo:2*lo].sum())
    m3=odd&(n%3==0); M3=int(s[m3].sum())
    free=odd&(n%3!=0); Nfree=int(free.sum())
    C=int(s[free&~S[lo:2*lo]].sum())
    print(r,"|",N,"|",P,"|",M3,"| %.3f"%(np.log(abs(M3))/np.log(3) if M3 else 0),"|",C,"|",P+C+M3,"| %.4f"%(P/(-M3*N/Nfree) if M3 else float('nan')))
