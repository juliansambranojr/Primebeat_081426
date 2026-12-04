import mpmath as mp, numpy as np
mp.mp.dps = 25
pi = mp.pi; e4 = mp.exp(1j*pi/4); I = 1j
def num(al, u): return mp.exp(al*u + I*u*u/(4*pi))
def gk(k, al):
    P = [mp.mpf(1), 2*pi*I*al]
    for j in range(2, k+1): P.append(2*pi*I*((j-1)*P[j-2] + al*P[j-1]))
    return P[k]*2*pi*e4*mp.exp(pi*I*al**2)
def Vclosed(p, kmax=3):
    q = mp.exp(2*pi*I*p); rho = 2*pi*I*(1-p); V = []
    for k in range(kmax+1):
        rhs = 2*pi*I*rho**k*num(p, rho) + q*sum(mp.binomial(k,j)*(2*pi*I)**(k-j)*gk(j, p-1) for j in range(k+1))
        rhs -= q*q*sum(mp.binomial(k,j)*(2*pi*I)**(k-j)*V[j] for j in range(k))
        V.append(rhs/(1+q*q))
    return V
def Vnum(k, p):
    h = pi*(1-2*p)/mp.sqrt(2)
    f = lambda x: e4*(e4*(x+I*h))**k*num(p, e4*(x+I*h))/(mp.exp(2*pi*I*p)*mp.exp(e4*(x+I*h)) - 1)
    return mp.quad(f, [-mp.inf, -10, 0, 10, mp.inf])
for p in [mp.mpf('0.0005'), mp.mpf('0.1'), mp.mpf('0.37'), mp.mpf('0.9995')]:
    Vc = Vclosed(p); Vn = [Vnum(k, p) for k in range(4)]
    kap = (I*Vc[1]/(4*pi) - Vc[3]/(12*pi**2))/e4
    print('p', p, 'max|Vc-Vn|', mp.nstr(max(abs(a-b) for a,b in zip(Vc,Vn)),3), 'kappa', mp.nstr(kap,6), '|kappa|*(2pi a)^-1/2(2pi)^-1/2*a^1.5/a ->', mp.nstr(abs(kap)/(2*pi),5))
