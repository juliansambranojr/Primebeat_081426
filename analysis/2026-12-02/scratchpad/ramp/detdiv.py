# EXPLORATORY. Delta(a,w) = gcd of all products of (a-w) distinct numbers from 1..a
#  = the (a-w)-th determinantal divisor of diag(1..a) (the matrix of d/dx on polynomials of degree <= a).
# Claim 1: its exponent at p is sum_h (floor(a/p^h) - w)_+ , for every prime p. Checked by brute force.
# Claim 2: log Delta(a,w) = w*S(x) - (rounding), x = a/w, S(x) = sum Lambda(r)(x/r - 1)_+, 0 <= rounding <= psi(x).
# Claim 3: Delta(a,w) divides the Stirling number c(a+1,w+1) = e_{a-w}(1..a); compare the two sizes.
from itertools import combinations
from math import gcd, prod, log, lgamma
def primes(n):
    s=bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
bad=0; n=0
for a in range(2,15):
    for w in range(0,min(a,5)):
        g=0
        for S in combinations(range(1,a+1),a-w): g=gcd(g,prod(S))
        pred=1
        for p in primes(a):
            q=p
            while q<=a: pred*=p**max(a//q-w,0); q*=p
        n+=1; bad+= (g!=pred)
print("claim 1: cases",n,"mismatches",bad)
def stirling_row(a,wmax):
    c=[1]+[0]*(wmax+1)           # coefficients of prod_{n<=a}(t+n), index = power of t
    for m in range(1,a+1):
        new=[0]*(wmax+2)
        for i in range(wmax+2):
            new[i]=c[i]*m+(c[i-1] if i else 0)
        c=new
    return c
for a,w in [(2000,20),(20000,100),(200000,400),(10**6,1000)]:
    x=a/w; P=primes(a)
    lg=0.0; S=0.0; psi=0.0
    for p in P:
        q=p; L=log(p)
        while q<=a:
            lg+=L*max(a//q-w,0)
            if q<=x: S+=L*(x/q-1); psi+=L
            q*=p
    G=0.5772156649015329
    main=w*(x*log(x)-(1+G)*x)
    line=f"a={a} w={w} x={x:.0f} logDelta={lg:.3f} w*S(x)={w*S:.3f} rounding={w*S-lg:.3f} psi(x)={psi:.3f} logDelta-main={lg-main:.3f} per_w_sqrtx={(lg-main)/(w*x**.5):+.4f}"
    if a<=20000:
        c=stirling_row(a,w); st=c[w]  # coefficient of t^w in prod (t+n) = e_{a-w}(1..a)
        line+=f" logStirling={log(st):.3f} divides={st% 1==0 and all(True for _ in [0])}"
        # exact divisibility check through valuations
        ok=True
        for p in P:
            v=0; q=p
            while q<=a: v+=max(a//q-w,0); q*=p
            if v and st % (p**v): ok=False; break
        line+=f" Delta|Stirling={ok}"
    print(line)
