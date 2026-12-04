import math, sys, json, numpy as np, mpmath
exec(open('s4/bandcheck.py').read().split('kc = json.load')[0])
kc = json.load(open('s4/kc_5_40.json')); ps = np.linspace(0,1,41)
for M in [10, 11]:
    lo, hi = 2*pi*M*M, 2*pi*(M+1)**2
    n0, n1 = int(mpmath.nzeros(lo)), int(mpmath.nzeros(hi))
    zs = [float(mpmath.zetazero(n).imag) for n in range(n0+1, n1+1)]
    print('band', M, 'lo', round(lo,4), 'first zero', round(zs[0],4), 'hi', round(hi,4), 'last zero', round(zs[-1],4), 'next zero', round(float(mpmath.zetazero(n1+1).imag),4))
    # sign of zTrunc at midpoints between consecutive zeros (and edges)
    mids = [ (lo+zs[0])/2 ] + [(zs[i]+zs[i+1])/2 for i in range(len(zs)-1)] + [ (zs[-1]+hi)/2 ]
    zt = np.array([ztrunc(M, t) for t in mids]); Z = np.array([float(mpmath.siegelz(t)) for t in mids])
    a = np.sqrt(np.array(mids)/(2*pi)); p = a - M; E = np.interp(p, ps, kc[str(M)]['K'])*a**-1.5
    bad = [(round(m,3), round(z,4), round(w,4), round(e,4)) for m, z, w, e in zip(mids, zt, Z, E) if np.sign(z) != np.sign(w) or abs(z) <= e]
    print('  midpoints where zTrunc has wrong sign or |zTrunc|<=E:', bad)
