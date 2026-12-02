# Exact denominator of the integrals of monomials over [0,1]^m with total degree <= 2N.
# int x^k = prod 1/(k_i+1); D(N,m) = lcm over sum k_i <= 2N of prod (k_i+1).
# v_p(D) = max sum_i a_i with sum_i p^{a_i} <= 2N + m (each part k_i+1 = p^{a_i} * 1 is optimal).
import math, sys
def primes(n):
    s=bytearray([1])*(n+1); s[0:2]=b'\x00\x00'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def vp_max(p, budget, m):
    # knapsack: m parts, part i costs p^a (a>=0), value a; maximize value with total cost <= budget
    # parts with a=0 cost 1. DP over parts on budget.
    best=[-1]*(budget+1); best[0]=0
    for _ in range(m):
        nb=[-1]*(budget+1)
        for c in range(budget+1):
            if best[c]<0: continue
            a=0; q=1
            while c+q<=budget:
                v=best[c]+a
                if v>nb[c+q]: nb[c+q]=v
                a+=1; q*=p
        best=nb
    return max(best)
def logD(N,m):
    B=2*N+m
    return sum(vp_max(p,B,m)*math.log(p) for p in primes(B))
def psi(x):
    x=int(x); return sum(math.log(p)*int(math.log(x)/math.log(p)+1e-12) for p in primes(x)) if x>=2 else 0.0
print("N m  logD   m*psi(2N+1)  sum_j<=m psi((2N+m)/j)  2N*m")
for m in (1,2,3,4,8):
    for N in (5,10,20,40):
        L=logD(N,m); A=m*psi(2*N+1); S=sum(psi((2*N+m)/j) for j in range(1,m+1))
        print(f"{N:3d} {m} {L:8.2f} {A:10.2f} {S:14.2f} {2*N*m:8d}")
