import numpy as np, sys
# a-units: K = PG*a^1.5*(...). C1 exact = |int Phi1*nd| over whole top line (r>=-H); R2 = int |e^Phi-1-Phi1| |nd|
def run(N, p):
    a = N + p; t = 2*np.pi*a*a; H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    e4 = np.exp(1j*np.pi/4)
    r = np.linspace(-H, 150, 600001); dr = r[1]-r[0]
    u = e4*r + 1j*np.pi*(1-2*p)
    nd = np.exp(p*u + 1j*u*u/(4*np.pi))/(np.exp(2j*np.pi*p)*np.exp(u) - 1)
    zc = u/(2j*np.pi*a)
    with np.errstate(all='ignore'):
        g = (-0.5 + 1j*t)*np.log(1+zc) - a*u - 1j*u*u/(4*np.pi)
    ph1 = -zc/2 + 1j*t*zc**3/3
    full = abs(np.sum((np.exp(g)-1)*nd)*dr*e4)         # true error (top line, r>=-H)
    c1 = abs(np.sum(ph1*nd)*dr*e4)
    near = np.abs(r) <= np.pi*a/2
    R2 = np.sum((np.abs(np.exp(g)-1-ph1)*np.abs(nd))[near])*dr
    absin = np.sum((np.abs(np.exp(g)-1)*np.abs(nd))[near])*dr
    s = PG*a**1.5
    return s*full, s*c1, s*R2, s*absin
for N in [int(x) for x in sys.argv[1].split(',')]:
    for p in [0.0005, 0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98, 0.9995]:
        f, c1, R2, ab = run(N, p)
        print('band',N,'p',p,'true',round(f,4),'C1exact',round(c1,4),'R2abs',round(R2,4),'C1+R2',round(c1+R2,4),'absinside',round(ab,4), flush=True)
