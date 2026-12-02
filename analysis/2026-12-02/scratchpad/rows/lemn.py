# exploratory: A_n = sl^(n)(0) from sl'' = -2 sl^3, sl(0)=0, sl'(0)=1; size against inert divisibility
from fractions import Fraction
from math import log, lgamma, factorial
N=401
c=[Fraction(0)]*(N+1); c[1]=Fraction(1)          # sl = sum c_n z^n
def cube(c,n):                                   # coefficient of z^n in sl^3, using c up to n-2
    sq=[Fraction(0)]*(n+1)
    for i in range(1,n+1):
        if c[i]==0: continue
        for j in range(1,n+1-i):
            if c[j]!=0: sq[i+j]+=c[i]*c[j]
    return sum(c[i]*sq[n-i] for i in range(1,n-1) if c[i]!=0)
for n in range(3,N+1):
    if n%4!=1: continue
    c[n]=Fraction(-2)*cube(c,n-2)/(n*(n-1))
def vp(m,p):
    v=0
    while m%p==0: m//=p; v+=1
    return v
print("A17 =",c[17]*factorial(17))
inert=[p for p in range(3,N+1) if p%4==3 and all(p%q for q in range(2,int(p**.5)+1))]
for n in (17,49,101,201,401):
    A=c[n]*factorial(n); assert A.denominator==1; A=abs(A.numerator)
    div=sum(vp(A,p)*log(p) for p in inert if p<=n)
    pred=sum(n*p/(p*p-1)*log(p) for p in inert if p<=n)
    worst=min(vp(A,p)-n*p/(p*p-1) for p in inert if p<=n)
    print(n,"v3",vp(A,3),"3n/8 %.1f"%(3*n/8),"log|A| %.1f"%log(A),"inert part %.1f"%div,
          "sum n p/(p^2-1) log p %.1f"%pred,"least v_p - n p/(p^2-1) %.2f"%worst,"log n! %.1f"%lgamma(n+1))
