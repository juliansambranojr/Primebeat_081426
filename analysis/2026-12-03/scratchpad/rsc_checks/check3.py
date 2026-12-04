from mpmath import mp, mpf, mpc, quad, exp, log, gamma, pi, sqrt, floor, linspace, cos, siegeltheta, re, im, arg
mp.dps = 25
I = mpc(0,1)
e4 = exp(I*pi/4)
def J0(p):  # leading saddle integral, line through 0 with direction e^{i pi/4}, from lower-left to upper-right
    f = lambda r: exp(p*r*e4 + I*(r*e4)**2/(4*pi)) / (exp(2*pi*I*p)*exp(r*e4) - 1) * e4
    return quad(f, list(linspace(-40, 40, 41)))
def Psi(p): return cos(2*pi*(p*p-p-mpf(1)/16))/cos(2*pi*p)
# 1. closed form of J0: compare J0(p) with Psi(p) times a factor; print the ratio
for p in [0.1, 0.3, 0.45, 0.6, 0.9]:
    p = mpf(p); j = J0(p)
    print('p', float(p), 'J0', mp.nstr(j,10), ' J0/Psi', mp.nstr(j/Psi(p),10), ' |J0/Psi|', mp.nstr(abs(j/Psi(p)),10), ' arg/pi', mp.nstr(arg(j/Psi(p))/pi, 10))
# 2. full leading term against roundTerm
for t in [100, 1000, 10000]:
    t = mpf(t); s = mpf(1)/2 + I*t; a = sqrt(t/(2*pi)); N = int(floor(a)); p = a-N
    lead = exp((s-1)*log(2*pi*I*a) - 2*pi*I*a*N) / gamma(s) * J0(p)
    th = siegeltheta(t)
    rt = (-1)**(N+1) * (t/(2*pi))**(-0.25) * Psi(p)
    v = re(exp(I*th)*lead)
    print('t', float(t), 'lead', float(v), 'roundTerm', float(rt), ' im part', float(im(exp(I*th)*lead)), ' (lead-rt)*t^.75', float((v-rt)*t**0.75))
