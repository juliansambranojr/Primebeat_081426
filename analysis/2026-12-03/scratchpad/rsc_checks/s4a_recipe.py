# The constant the S4a proof recipe gives (Hardy units, times a^{3/2}).
# near |r| <= R0: |e^g - 1| <= gam*exp(gam), gam = |z|/(2(1-|z|)) + t|z|^3/(3(1-|z|)), |z| <= (|r| + pi|1-2p|)/(2 pi a)
# far: |exact| and |lead| separately; below r = -H: lead only.  den = |1 + e^{e4 r}|.
import numpy as np, sys
def K(N, p, R0frac=0.5):
    a = N + p; t = 2*np.pi*a*a; A = 2*np.pi*(N+0.5); H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5 * np.sqrt(1+np.exp(-2*np.pi*t))
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H - 60, 200, 400001); dr = r[1]-r[0]
    den = np.abs(1 + np.exp(e4*r))
    lead = np.exp(r*(4*p-1)/(2*np.sqrt(2)) - r*r/(4*np.pi))/den
    v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
    with np.errstate(all='ignore'):
        ex = np.exp(t*np.arctan(v/(A+v)) - N*v)*np.sqrt(2*np.pi*a/X)/den
    z = (np.abs(r) + np.pi*abs(1-2*p))/(2*np.pi*a)
    with np.errstate(all='ignore'):
        gam = z/(2*(1-z)) + t*z**3/(3*(1-z))
    R0 = R0frac*np.pi*a
    near = (np.abs(r) <= R0) & (r >= -H) & (z < 1)
    far = (~near) & (r >= -H)
    below = r < -H
    tot = np.sum(lead[near]*gam[near]*np.exp(gam[near])) + np.sum(ex[far] + lead[far]) + np.sum(lead[below])
    return PG*tot*dr*a**1.5
Ns = [int(x) for x in sys.argv[1].split(',')]
for R0f in [0.3, 0.5]:
    for N in Ns:
        ks = [K(N, p, R0f) for p in [0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98]]
        print('R0=%.1f*pi*a' % R0f, 'band', N, ' K by p:', [round(k, 3) for k in ks], ' max', round(max(ks), 3), flush=True)
