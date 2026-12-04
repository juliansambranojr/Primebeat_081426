import numpy as np, sys
# Full elementary chain. near majorant extended to all r (Gaussian moments in closed form);
# far: concave tangent at +-R0 with den >= d0 e^{max(0,r)/sqrt2}; plus lead on far and below.
def K(N, p, kap, lam):
    a = N + p; t = 2*np.pi*a*a; A = 2*np.pi*(N+0.5); H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    d0 = 1-np.exp(-np.pi/2)
    r = np.linspace(-H-80, 250, 600001); dr = r[1]-r[0]
    c = np.pi*(1-2*p); R0 = kap*np.pi*a
    zmax = (R0 + np.pi)/(2*np.pi*a); m = 1/(1-zmax)
    U2 = r*r + np.sqrt(2)*r*c + c*c
    Ul = (U2 + lam*lam)/(2*lam)              # U <= (U^2+lam^2)/(2 lam)
    Gp = (m/a)*(Ul/(4*np.pi) + U2*Ul/(12*np.pi**2))
    expo = m*Ul/(4*np.pi*a) + m*U2*(R0+np.pi)/(12*np.pi**2*a)
    dexp = np.maximum(0,r)/np.sqrt(2)
    le = r*(4*p-1)/(2*np.sqrt(2)) - dexp - r*r/(4*np.pi)
    nearAll = np.sum(Gp*np.exp(np.minimum(expo+le,700)))*dr/d0
    f = lambda rr: t*np.arctan((rr/np.sqrt(2))/(A+rr/np.sqrt(2))) - N*rr/np.sqrt(2)
    fp = lambda rr: 2*H*t/((2*H+rr)**2 + rr**2) - N/np.sqrt(2)
    v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
    pref = np.sqrt(2*np.pi*a/X)/(d0*np.exp(dexp))
    with np.errstate(all='ignore'):
        ex_tan = np.where(r > 0, np.exp(f(R0) + fp(R0)*(r-R0)), np.exp(f(-R0) + fp(-R0)*(r+R0)))*pref
    far = (np.abs(r) > R0) & (r >= -H)
    lead = np.exp(le)/d0
    farI = np.sum((ex_tan + lead)[far])*dr
    below = np.sum(lead[r < -H])*dr
    s = PG*a**1.5
    return s*nearAll, s*farI, s*below, fp(R0) < 0 and fp(-R0) > 0
kaps=[float(x) for x in sys.argv[2].split(',')]; lams=[float(x) for x in sys.argv[3].split(',')]
for N in [int(x) for x in sys.argv[1].split(',')]:
  for kap in kaps:
    for lam in lams:
        rows=[K(N,p,kap,lam) for p in [0.02,0.1,0.25,0.5,0.75,0.9,0.98]]
        tot=[x[0]+x[1]+x[2] for x in rows]
        print('band',N,'kap',kap,'lam',lam,'max',round(max(tot),3),'near',round(max(x[0] for x in rows),3),'far',round(max(x[1] for x in rows),3),'ok',all(x[3] for x in rows),flush=True)
