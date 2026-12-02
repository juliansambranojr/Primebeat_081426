# Rebuild the array from pi(2^m), m = 0..92, in the OEIS genre's convention (A376682):
# D(n,k) = n-th term (n >= 0) of the k-th forward differences of A036378, read by antidiagonals
# downward: D(s,0), D(s-1,1), ..., D(0,s). Compare with the old draft's terms.
import sys, json
pi = [int(x) for x in open(sys.argv[1]).read().split()]
b = {int(l.split()[0]): int(l.split()[1]) for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')}
print("pi list rows", len(pi), "| equals b007053 on", sum(b.get(m) == pi[m] for m in range(len(pi))), "of", len(pi))
a = [pi[n+1] - pi[n] for n in range(len(pi)-1)]          # A036378(n), n = 0..91
D = {}
for n in range(len(a)): D[(n,0)] = a[n]
for k in range(1, len(a)):
    for n in range(len(a)-k): D[(n,k)] = D[(n+1,k-1)] - D[(n,k-1)]
terms = [D[(s-k,k)] for s in range(len(a)) for k in range(s+1)]
print("terms", len(terms), "antidiagonals", len(a))
zeros = [(n,k) for (n,k),v in D.items() if v == 0 and k >= 1]
print("zeros with k>=1:", sorted(zeros, key=lambda t: t[0]+t[1]), "of", sum(1 for (n,k) in D if k>=1), "cells with k>=1")
print("zeros with k=0:", [(n,k) for (n,k),v in D.items() if v==0 and k==0])
# the old draft's (r,d) cells: A(r,d) = D(r-1-d, d)
for r,d in [(2,1),(4,1),(8,3),(20,6)]: print(f"  A({r},{d}) -> D({r-1-d},{d}) =", D[(r-1-d,d)])
print("first 40:", ", ".join(map(str, terms[:40])))
old = [int(x) for x in open(sys.argv[3]).read().replace(',', ' ').split()]
print("old draft first 12:", old[:12], "| same as new:", old[:len(old)] == terms[:len(old)])
# data line length as OEIS shows it: about 260 characters
s, n = "", 0
for t in terms:
    nxt = (s + ", " if s else "") + str(t)
    if len(nxt) > 260: break
    s, n = nxt, n + 1
print("terms in 260 chars:", n); print(s)
pos = next(i for i,t in enumerate(terms,1) if abs(t) > 1); print("first |a|>1 at position", pos)
open(sys.argv[4], "w").write("".join(f"{i} {t}\n" for i,t in enumerate(terms)))
print("max digits", max(len(str(abs(t))) for t in terms))
