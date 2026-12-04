"""Exploratory: band run with E(t) = Kc(M, p(t)) * a^{-3/2} (Hardy units), Kc from the closed chain."""
import math, sys, json
import numpy as np, mpmath
mpmath.mp.dps = 15
pi = math.pi
def c0(p):
    d = math.cos(2*pi*p)
    if abs(d) < 1e-9: p += 1e-7; d = math.cos(2*pi*p)
    return math.cos(2*pi*(p*p - p - 1/16))/d
def ztrunc(M, t):
    th = float(mpmath.siegeltheta(t)); s = sum(n**-0.5*math.cos(th - t*math.log(n)) for n in range(1, M+1))
    c = t/(2*pi); return 2*s + (-1)**(M+1)*c**-0.25*c0(math.sqrt(c) - M)
def count(vals, err):
    sg = [np.sign(v) for v, e in zip(vals, err) if abs(v) > e]
    return sum(1 for a, b in zip(sg, sg[1:]) if a != b)
kc = json.load(open(sys.argv[3])); ps = np.linspace(0, 1, 41)
per = int(sys.argv[4]) if len(sys.argv) > 4 else 20
BANDS = [int(x) for x in sys.argv[5].split(",")] if len(sys.argv) > 5 else range(int(sys.argv[1]), int(sys.argv[2])+1)
for M in BANDS:
    lo, hi = 2*pi*M*M, 2*pi*(M+1)**2
    nz = int(mpmath.nzeros(hi)) - int(mpmath.nzeros(lo))
    dens = max(math.log(hi/(2*pi))/(2*pi), 0.2)
    ts = np.linspace(lo, hi, max(400, int((hi-lo)*dens*per))+1)[1:]
    zt = np.array([ztrunc(M, t) for t in ts])
    a = np.sqrt(ts/(2*pi)); p = a - M
    K = np.interp(p, ps, kc[str(M)]['K'])
    E = K*a**-1.5
    k0 = count(zt, 0*E); kE = count(zt, E)
    print(dict(M=M, zeros=nz, changes_E0=k0, changes_E=kE, ok=kE >= nz), flush=True)
