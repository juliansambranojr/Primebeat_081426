import numpy as np, sys
# pointwise-elementary bound of |e^Phi - 1 - Phi1| on near zone; exact |nd|; far: exact ex+lead; a-units
def run(N, p, kap=0.5):
    a = N + p; t = 2*np.pi*a*a; H = np.sqrt(2)*np.pi*(N+0.5); A = 2*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H, 150, 400001); dr = r[1]-r[0]
    u = e4*r + 1j*np.pi*(1-2*p)
    den = np.abs(1+np.exp(e4*r))
    lead = np.exp(r*(4*p-1)/(2*np.sqrt(2)) - r*r/(4*np.pi))/den
    nd = np.exp(p*u + 1j*u*u/(4*np.pi))/(np.exp(2j*np.pi*p)*np.exp(u) - 1)
    zc = u/(2j*np.pi*a); z = np.abs(zc)
    ph1 = -zc/2 + 1j*t*zc**3/3
    c1 = abs(np.sum(ph1*nd)*dr*e4)
    R0 = kap*np.pi*a
    near = (np.abs(r) <= R0) & (z < 1)
    with np.errstate(all='ignore'):
        gam = z/(2*(1-z)) + t*z**3/(3*(1-z))
        d = z**2/(4*(1-z)) + t*z**4/(4*(1-z))          # |Phi - Phi1|
        w2 = gam**2*np.exp(gam)/2 + d                  # |e^Phi-1-Phi| + |Phi-Phi1|
        v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
        ex = np.exp(t*np.arctan(v/(A+v)) - N*v)*np.sqrt(2*np.pi*a/X)/den
        ph1abs = np.abs(ph1)
    far = (~near)
    R2 = np.sum((w2*lead)[near])*dr + np.sum((ex + lead*(1+ph1abs))[far])*dr
    s = PG*a**1.5
    return s*c1, s*R2
for N in [int(x) for x in sys.argv[1].split(',')]:
    rows = [(p,)+run(N,p) for p in [0.0005, 0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98, 0.9995]]
    print('band',N, [(p, round(c,4), round(R,4), round(c+R,4)) for p,c,R in rows], flush=True)
