import numpy as np, sys
# Hardy-unit constants (t^-3/4), near zone only, exact far, for band 28/33; several pointwise bounds
def K(N, p, mode, kap=0.5):
    a = N + p; t = 2*np.pi*a*a; H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H, 120, 400001); dr = r[1]-r[0]
    den = np.abs(1 + np.exp(e4*r))
    lead = np.exp(r*(4*p-1)/(2*np.sqrt(2)) - r*r/(4*np.pi))/den
    u = e4*r + 1j*np.pi*(1-2*p); zc = u/(2j*np.pi*a); z = np.abs(zc)
    g = (-0.5 + 1j*t)*np.log(1+zc) - a*u - 1j*u*u/(4*np.pi)
    if mode == 'signed': val = abs(np.sum((np.exp(g)-1)*lead*np.exp(1j*0)*0 + (np.exp(g)-1)*(np.exp(r*(4*p-1)/(2*np.sqrt(2))*0)))) ; 
    if mode == 'absexact': w = np.abs(np.exp(g)-1)
    if mode == 'exactg': w = np.abs(g)*np.exp(np.maximum(0, g.real))
    if mode == 'gamexp': gam = z/(2*(1-z)) + t*z**3/(3*(1-z)); w = gam*np.exp(gam)
    if mode == 'gamre':
        gam = z/(2*(1-z)) + t*z**3/(3*(1-z))
        # Re g <= -1/2 log|1+z| + t|Im(log(1+z)-z+z^2/2) - Im(z^3/3)|... use Re g exact-ish: leading -t Im(z^3)/3 + remainder
        lead3 = -t*np.imag(zc**3)/3; rem = -0.5*np.log(np.abs(1+zc)) + t*z**4/(4*(1-z))
        w = gam*np.exp(np.maximum(0, lead3 + rem))
    near = np.abs(r) <= kap*np.pi*a
    return PG*np.sum((w*lead)[near])*dr*(t)**0.75
for N in [int(x) for x in sys.argv[1].split(',')]:
    for mode in ['absexact','exactg','gamre','gamexp']:
        ks=[K(N,p,mode) for p in np.linspace(0.01,0.99,15)]
        print('band',N,mode,'max',round(max(ks),3),'argmax p',round(np.linspace(0.01,0.99,15)[int(np.argmax(ks))],2),flush=True)
