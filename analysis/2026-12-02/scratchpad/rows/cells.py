# EXPLORATORY. Rebuild the zeta paper's example table (II.11): q=3, d=23, N=16.
# cell of r: row (1+chi_3(r))/2, column {r,-r} mod 16. Counted: primes p<=61, p!=2,3, with chi_23(p)!=1.
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
primes=[p for p in range(5,62) if all(p%k for k in range(2,int(p**.5)+1))]
cols=[1,3,5,7]; tab={(v,c):[] for v in (0,1) for c in cols}
for p in primes:
    if leg(p,23)==1: continue
    v=(1+leg(p,3))//2; c=min(p%16,16-p%16)
    tab[(v,c)].append(p)
for v in (0,1): print(v,[tab[(v,c)] for c in cols])
# the same cells by digits: column = low 4 binary digits up to sign, row = class mod 3
for p in primes:
    if leg(p,23)!=1: print(p, format(p,'06b'), 'mod3=',p%3, 'mod48=',p%48)
