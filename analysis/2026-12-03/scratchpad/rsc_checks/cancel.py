from mpmath import mp, mpf, mpc, quad, exp, log, pi, sqrt, linspace, inf, gamma
mp.dps = 30
I = mpc(0,1); e4 = exp(I*pi/4)
for N, p in [(1,0.95),(5,0.95),(5,0.05),(13,0.5),(28,0.8)]:
    a = N + mpf(p); t = 2*pi*a*a; s = mpf(1)/2 + I*t
    X = lambda r: 2*pi*I*(N+mpf(1)/2) + e4*r
    H = sqrt(2)*pi*(N+mpf(1)/2)
    pts = [-H] + list(linspace(-H, 60, 160))[1:] + [inf]
    L = quad(lambda r: exp((s-2)*log(X(r)) - N*X(r))*e4, pts)
    c = N**(1-s)/(s-1) - L/gamma(s)
    print(N, p, 'N^(1-s)/(s-1) =', mp.nstr(abs(N**(1-s)/(s-1)),5), ' |difference| =', mp.nstr(abs(c),5))
