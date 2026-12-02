# EXPLORATORY. digit sign over primes below 2^j, split by class mod 3, against the scaffold term.
import numpy as np
J=26; N=1<<J
sv=np.ones(N,dtype=bool); sv[:2]=False
for i in range(2,int(N**.5)+1):
    if sv[i]: sv[i*i::i]=False
n=np.arange(N,dtype=np.int64)
pc=np.zeros(N,dtype=np.int8)
for b in range(J): pc+=((n>>b)&1).astype(np.int8)
ds=1-2*(pc&1).astype(np.int64)
m3=n%3
print("j  P1 pred1 resid1 | P2 pred2 resid2 | sqrt(pi)")
for j in range(12,J+1):
    M=1<<j; out=[]
    for a in (1,2):
        sel=(m3[:M]==a)
        Ba=int(ds[:M][sel].sum()); cnt=int(sel.sum())
        pr=sv[:M]&sel; pia=int(pr.sum()); Pa=int(ds[:M][pr].sum())
        # odd numbers only carry primes: scaffold term over odd n in class a
        od=sel&((n[:M]&1)==1); Bo=int(ds[:M][od].sum()); co=int(od.sum())
        pred=Bo*pia/co
        out+= [Pa, round(pred,1), round(Pa-pred,1)]
    print(j,*out[:3],"|",*out[3:],"|",round(float(sv[:M].sum())**.5,1))
