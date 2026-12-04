import numpy as np, mpmath as mp
mp.mp.dps = 30
e4 = mp.exp(1j*mp.pi/4)
def M(k, p, h=None):
    # integral over x of e4 * u^k * num/den, u = e4*(x + i h), Mordell line with sqrt2 h + 2 pi p = pi
    if h is None: h = mp.pi*(1-2*p)/mp.sqrt(2)
    f = lambda x: e4*(e4*(x+1j*h))**k*mp.exp(p*e4*(x+1j*h) + 1j*(e4*(x+1j*h))**2/(4*mp.pi))/(mp.exp(2j*mp.pi*p)*mp.exp(e4*(x+1j*h)) - 1)
    return mp.quad(f, [-mp.inf, -10, 0, 10, mp.inf])
def G0(p):
    c0 = mp.cos(2*mp.pi*(p*p - p - mp.mpf(1)/16))/mp.cos(2*mp.pi*p)
    return 2*mp.pi*c0*mp.exp(-1j*mp.pi*(p*p + mp.mpf(5)/8))
for p in [mp.mpf('0.1'), mp.mpf('0.37'), mp.mpf('0.9')]:
    m = [M(k, p) for k in range(4)]
    d = [mp.diff(G0, p, n) for n in range(4)]
    # recursion M_{k+1} = (M_k' + 2 pi i p M_k + 2 pi i k M_{k-1})/2, computed symbolically via derivative of functions
    M1f = lambda q: (mp.diff(G0, q) + 2j*mp.pi*q*G0(q))/2
    M2f = lambda q: (mp.diff(M1f, q) + 2j*mp.pi*q*M1f(q) + 2j*mp.pi*G0(q))/2
    M3f = lambda q: (mp.diff(M2f, q) + 2j*mp.pi*q*M2f(q) + 4j*mp.pi*M1f(q))/2
    print('p', p, 'M0', mp.nstr(m[0],8), 'G0', mp.nstr(G0(p),8))
    print('   M1', mp.nstr(m[1],8), 'rec', mp.nstr(M1f(p),8))
    print('   M2', mp.nstr(m[2],8), 'rec', mp.nstr(M2f(p),8))
    print('   M3', mp.nstr(m[3],8), 'rec', mp.nstr(M3f(p),8))
