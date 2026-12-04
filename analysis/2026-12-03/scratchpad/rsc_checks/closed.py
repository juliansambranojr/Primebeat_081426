import numpy as np, sys
# pointwise-elementary chain: den >= 1-e^{-pi/2}; 1/(1-|z|) <= m on near zone; exact |u|.
def K(N, p, R0frac=0.5, denfloor=True):
    a = N + p; t = 2*np.pi*a*a; A = 2*np.pi*(N+0.5); H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H - 60, 200, 300001); dr = r[1]-r[0]
    den = np.abs(1 + np.exp(e4*r))
    d0 = 1-np.exp(-np.pi/2)
    dd = d0*np.exp(np.maximum(0,r)/np.sqrt(2)) if denfloor else den
    gauss = np.exp(r*(4*p-1)/(2*np.sqrt(2)) - r*r/(4*np.pi))
    lead = gauss/dd
    c = np.pi*(1-2*p)
    U = np.sqrt(r*r + np.sqrt(2)*r*c + c*c)
    R0 = R0frac*np.pi*a
    zmax = (R0 + np.pi)/(2*np.pi*a); m = 1/(1-zmax)
    G = m*(U/(4*np.pi*a) + U**3/(12*np.pi**2*a))
    near = (np.abs(r) <= R0) & (r >= -H)
    # far: concave tangent bound of f(r)=t*arctan(v/(A+v)) - N v, v=r/sqrt2
    f = lambda rr: t*np.arctan((rr/np.sqrt(2))/(A+rr/np.sqrt(2))) - N*rr/np.sqrt(2)
    fp = lambda rr: 2*H*t/((2*H+rr)**2 + rr**2) - N/np.sqrt(2)
    v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
    pref = np.sqrt(2*np.pi*a/X)/dd
    ex_exact = np.exp(f(r))*pref
    ex_tan = np.where(r > 0, np.exp(f(R0) + fp(R0)*(r-R0)), np.exp(f(-R0) + fp(-R0)*(r+R0)))*pref
    far = (~near) & (r >= -H); below = r < -H
    nearI = np.sum((G*np.exp(G)*lead)[near])*dr
    farI = np.sum((ex_tan + lead)[far])*dr
    farE = np.sum((ex_exact + lead)[far])*dr
    belowI = np.sum(lead[below])*dr
    s = PG*a**1.5
    return s*nearI, s*farI, s*farE, s*belowI, fp(R0), fp(-R0)
for N in [int(x) for x in sys.argv[1].split(',')]:
    rows = [(p,)+K(N,p) for p in [0.02,0.1,0.25,0.5,0.75,0.9,0.98]]
    print('band',N,'max total', round(max(x[1]+x[2]+x[4] for x in rows),3),
          [(x[0], round(x[1],3), round(x[2],3), round(x[3],3), round(x[4],4), round(x[5],2), round(x[6],2)) for x in rows], flush=True)
