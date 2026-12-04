"""Exploratory: per band M, the largest K such that the run of zTrunc M, using only points where
|zTrunc| > K * t^(-3/4) (Hardy units), still shows as many sign changes as zeta has zeros in the band."""
import math, sys
import numpy as np, mpmath
mpmath.mp.dps = 15
pi = math.pi
def c0(p):
    d = math.cos(2*pi*p); return 0.0 if d == 0 else math.cos(2*pi*(p*p - p - 1/16))/d
def ztrunc(M, t):
    th = float(mpmath.siegeltheta(t)); s = sum(n**-0.5*math.cos(th - t*math.log(n)) for n in range(1, M+1))
    c = t/(2*pi); return 2*s + (-1)**(M+1)*c**-0.25*c0(math.sqrt(c) - M)
def count(vals, err):
    sg = [np.sign(v) for v, e in zip(vals, err) if abs(v) > e]
    return sum(1 for a, b in zip(sg, sg[1:]) if a != b)
M0, M1, per = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for M in range(M0, M1+1):
    lo, hi = 2*pi*M*M, 2*pi*(M+1)**2
    nz = int(mpmath.nzeros(hi)) - int(mpmath.nzeros(lo))
    dens = max(math.log(hi/(2*pi))/(2*pi), 0.2)
    ts = np.linspace(lo, hi, max(400, int((hi-lo)*dens*per))+1)[1:]
    zt = np.array([ztrunc(M, t) for t in ts]); w = ts**-0.75
    if count(zt, 0*w) < nz: print(dict(M=M, zeros=nz, Kmax=None), flush=True); continue
    a, b = 0.0, 1e4
    for _ in range(40):
        m = (a+b)/2
        if count(zt, m*w) >= nz: a = m
        else: b = m
    print(dict(M=M, zeros=nz, Kmax=round(a, 3)), flush=True)
