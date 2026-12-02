from itertools import combinations
from math import gcd, prod, factorial
def primes(n): return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
def G(a,w):
    r=1
    for p in primes(a):
        h=1
        while p**h<=a:
            r*=p**max(a//p**h-w,0); h+=1
    return r
bad=0; n=0
for a in range(2,15):
    for w in range(1,a):
        g=0
        for miss in combinations(range(1,a+1),w):
            g=gcd(g,factorial(a)//prod(miss))
        n+=1; bad+= (g!=G(a,w))
print("pairs",n,"gcd differs from G in",bad)
