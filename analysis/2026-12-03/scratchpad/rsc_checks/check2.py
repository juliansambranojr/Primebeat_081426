from mpmath import mp, mpf, mpc, quad, exp, log, gamma, zeta, pi, sqrt, floor, linspace
mp.dps = 30
I = mpc(0,1)
def run(t, q=mpf(1)/2):
    s = mpf(1)/2 + I*t
    a = sqrt(t/(2*pi)); N = int(floor(a))
    k = lambda x: exp((s-1)*log(x) - N*x) * (1/(exp(x)-1) - 1/x)
    e4 = exp(I*pi/4); c = 2*pi*I*(N+q)
    rA = -pi*sqrt(2)*(N+q); xA = c + rA*e4
    seg = quad(lambda u: k(u*xA)*xA, linspace(0,1,9))
    Lint = quad(lambda r: k(c + r*e4)*e4, list(linspace(rA, 40, 60)) + [80, 200])
    chi = 2**s * pi**(s-1) * mp.sin(pi*s/2) * gamma(1-s)
    S1 = sum(mpf(n)**(-s) for n in range(1,N+1)); S2 = sum(mpf(m)**(s-1) for m in range(1,N+1))
    rhs = S1 + chi*(1+exp(I*pi*s))*S2 + mpf(N)**(1-s)/(s-1) + (seg+Lint)/gamma(s)
    print('t', float(t), 'N', N, '|zeta - rhs| =', mp.nstr(abs(zeta(s)-rhs), 5), ' |zeta| =', mp.nstr(abs(zeta(s)),5))
for t in [30, 100, 1000]:
    run(mpf(t))
