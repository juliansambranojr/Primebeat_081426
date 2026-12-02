# exploratory: the norm product prod_{k<=K}(k^2+d) against K!^2, d = 23, q = 1
from math import log, lgamma
d=23
def primes(n):
    s=bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def leg(p): return 0 if p==d else (1 if pow(p%d,(d-1)//2,d)==1 else -1)
for K in (10**3,10**4,10**5,10**6):
    P=primes(K)
    inert=split=0.0
    for p in P:
        if p==2:
            chi=1   # d = 23 = 7 mod 8: 2 splits
        else: chi=leg(p)
        h=1; q=p
        while q<=K:
            if chi==-1 and h%2==1: inert+=2*(K//q)*log(p)
            if chi==1: split+=2*(K//q)*log(p)
            q*=p; h+=1
    logF=sum(log(k*k+d) for k in range(1,K+1))
    fact2=2*lgamma(K+1)
    print(K, "inert part of K!^2 (odd h) %.1f"%inert, "split part %.1f"%split,
          "2logK! %.1f"%fact2, "logF %.1f"%logF, "2logK!-logF %.1f"%(fact2-logF),
          "K log K %.1f"%(K*log(K)))
