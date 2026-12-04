import numpy as np, sys
def K(N, p, mode, R0frac=0.5):
    a = N + p; t = 2*np.pi*a*a; A = 2*np.pi*(N+0.5); H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H - 60, 200, 300001); dr = r[1]-r[0]
    den = np.abs(1 + np.exp(e4*r))
    lead = np.exp(r*(4*p-1)/(2*np.sqrt(2)) - r*r/(4*np.pi))/den
    v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
    with np.errstate(all='ignore'):
        ex = np.exp(t*np.arctan(v/(A+v)) - N*v)*np.sqrt(2*np.pi*a/X)/den
    u = e4*r + 1j*np.pi*(1-2*p); zc = u/(2j*np.pi*a); z = np.abs(zc)
    s1 = -0.5 + 1j*t
    with np.errstate(all='ignore'):
        g = s1*np.log(1+zc) - a*u - 1j*u*u/(4*np.pi)
        if mode == 'exactg':      # |g| e^{max(0,Re g)}
            w = np.abs(g)*np.exp(np.maximum(0, g.real))
        elif mode == 'uexact':    # Taylor bound with exact |u|, e^{|g|}
            gam = z/(2*(1-z)) + t*z**3/(3*(1-z)); w = gam*np.exp(gam)
        elif mode == 'split':     # |g1+g3| bound, Re g bound by Re(-u^3/(12 pi^2 a)) + remainders
            g13 = 1j*u/(4*np.pi*a) - u**3/(12*np.pi**2*a)
            rem = z**2/(2*(1-z))*0.5 + t*z**4/(4*(1-z))       # |-(1/2)(log(1+z)-z)| + t|rho_4|
            gb = np.abs(g13) + rem
            reb = g13.real + rem
            w = gb*np.exp(np.maximum(0, reb))
    R0 = R0frac*np.pi*a
    near = (np.abs(r) <= R0) & (r >= -H) & (z < 1)
    far = (~near) & (r >= -H); below = r < -H
    tot = np.sum(lead[near]*w[near]) + np.sum(ex[far] + lead[far]) + np.sum(lead[below])
    return PG*tot*dr*a**1.5
for mode in sys.argv[2].split(','):
    for N in [int(x) for x in sys.argv[1].split(',')]:
        ks = [K(N, p, mode) for p in [0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98]]
        print(mode, 'band', N, [round(k, 3) for k in ks], 'max', round(max(ks), 3), flush=True)
