# Hankel determinants of t_j = (4j-2)! * c_{2j}, c = Laurent coefficients of wp with g2=4, g3=0 (unit 0692's numbers).
# For each size n: log|numerator of det|, its part at primes 3 mod 4 (inert), at 2, at primes 1 mod 4 below B, and the rest.
from fractions import Fraction as F
from math import log, factorial
N=26
c={2:F(1,5)}
for k in range(4,2*N+2,2):
    c[k]=F(3,(2*k+1)*(k-3))*sum(c[m]*c[k-m] for m in range(2,k-1,2) if (k-m) in c)
t=[None]+[factorial(4*j-2)*c[2*j] for j in range(1,N+1)]
def det(M):
    n=len(M); M=[r[:] for r in M]; d=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
B=20000
s=bytearray([1])*(B+1)
for i in range(2,int(B**.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
P=[i for i in range(2,B+1) if s[i]]
def parts(x):
    x=abs(x); tot=log(x); ine=two=spl=0.0
    for p in P:
        v=0
        while x%p==0: x//=p; v+=1
        if v:
            if p==2: two+=v*log(p)
            elif p%4==3: ine+=v*log(p)
            else: spl+=v*log(p)
    return tot,ine,two,spl,log(x) if x>1 else 0.0
print("single entries: j order log_num inert inert/log_num")
for j in (5,10,20,26):
    tot,ine,two,spl,rest=parts(t[j].numerator); print(j,4*j-2,round(tot,3),round(ine,3),round(ine/tot,4))
print("Hankel det[t_{i+j+1}], n: log_num log_den inert two split<B rest inert/log_num sum_of_diag_inert")
for n in range(1,13):
    d=det([[t[i+j+1] for j in range(n)] for i in range(n)])
    tot,ine,two,spl,rest=parts(d.numerator)
    diag=sum(parts(t[2*i+1].numerator)[1] for i in range(n))
    print(n,round(tot,3),round(log(d.denominator),3),round(ine,3),round(two,3),round(spl,3),round(rest,3),round(ine/tot,4),round(diag,3))
