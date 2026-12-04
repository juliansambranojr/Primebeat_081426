import math, mpmath, numpy as np
mpmath.mp.dps = 20
pi = math.pi
def c0(p):
    d = math.cos(2*pi*p); return math.cos(2*pi*(p*p - p - 1/16))/d
def ztrunc(M, t):
    th = float(mpmath.siegeltheta(t)); s = sum(n**-0.5*math.cos(th - t*math.log(n)) for n in range(1, M+1))
    c = t/(2*pi); return 2*s + (-1)**(M+1)*c**-0.25*c0(math.sqrt(c) - M)
for M in [5, 28, 33]:
    ts = np.linspace(2*pi*M*M+0.5, 2*pi*(M+1)**2-0.5, 400)
    e = [abs(float(mpmath.siegelz(t)) - ztrunc(M, t)) for t in ts if abs(math.cos(2*pi*(math.sqrt(t/2/pi)-M)))>0.05]
    ts2 = [t for t in ts if abs(math.cos(2*pi*(math.sqrt(t/2/pi)-M)))>0.05]
    k34 = max(x*t**0.75 for x, t in zip(e, ts2)); ka = max(x*(t/2/pi)**0.75 for x, t in zip(e, ts2))
    print('band', M, 'max err in t^-3/4 units', round(k34, 4), 'in (t/2pi)^-3/4 = a^-3/2 units', round(ka, 4))
