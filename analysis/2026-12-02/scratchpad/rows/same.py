# EXPLORATORY. One array of the primes up to 64: row m = bit length, cell = (symbol mod 3, class mod 16 up to sign).
def leg(a,p):
    a%=p
    return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
P=[p for p in range(2,65) if all(p%k for k in range(2,int(p**.5)+1))]
arr={}
for p in P:
    m=p.bit_length() if p>2 else 1
    cell=(leg(p,3),min(p%16,16-p%16))
    arr.setdefault((m,cell),[]).append(p)
cells=sorted({c for (_,c) in arr})
print("cells",cells)
rows=[sum(len(v) for (m,c),v in arr.items() if m==mm) for mm in range(1,7)]
print("sum over cells, rows 1..6:",rows," N(m) from pi(2^m): ",[1,1,2,2,5,7])
for c in cells: print("cell",c,"sum over rows:",sorted(sum((v for (m,cc),v in arr.items() if cc==c),[])))
# depth: tableFrom on rows vs sum of cell tables at (6,2)
def tab(row,r,d): return row(r) if d==0 else tab(row,r,d-1)-tab(row,r-1,d-1)
N=lambda r: rows[r-1] if 1<=r<=6 else 0
cr=lambda c:(lambda r: len(arr.get((r,c),[])))
print("T(6,2) from the row:",tab(N,6,2)," from the cells:",sum(tab(cr(c),6,2) for c in cells))
print("T(6,3) from the row:",tab(N,6,3)," from the cells:",sum(tab(cr(c),6,3) for c in cells))
