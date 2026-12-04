# Best possible first-order (absolute-value) constant: K = a^{3/2} * (E1+E2+E3+E4), Hardy units.
from mpmath import mp, mpf, mpc, quad, exp, log, pi, sqrt, cosh, linspace, inf, siegelz, cos, siegeltheta
import sys
mp.dps = 30
I = mpc(0,1); e4 = exp(I*pi/4)
def pieces(N, p):
    a = N + mpf(p); t = 2*pi*a*a; s = mpf(1)/2 + I*t
    H = sqrt(2)*pi*(N + mpf(1)/2)
    PG = (2*pi*a)**(-0.5) * sqrt(1/(2*pi))          # |P|/|Gamma(s)|, large-t form
    def X(r): return 2*pi*I*(N+mpf(1)/2) + e4*r
    def u(r): return X(r) - 2*pi*I*a
    def ratio(r):
        uu = u(r); z = uu/(2*pi*I*a)
        return exp((s-1)*log(1+z) - N*uu)/(exp(X(r))-1)
    def lead(r):
        uu = u(r); return exp(p*uu + I*uu**2/(4*pi))/(exp(2*pi*I*p)*exp(uu)-1)
    pts = [-H] + [x for x in linspace(-H, 60, 120)][1:] + [inf]
    E1 = PG*quad(lambda r: abs(ratio(r)-lead(r)), pts)
    E2 = PG*quad(lambda r: abs(lead(r)), [-inf, -H])
    E3 = PG*quad(lambda r: abs(ratio(r)*(exp(X(r))-1)/X(r)), pts)
    E4 = sqrt(N)/abs(s-1)
    k = a**1.5
    # the true error of zTrunc (Hardy units), for comparison
    th = siegeltheta(t)
    main = 2*sum(cos(th - t*log(n))/sqrt(n) for n in range(1, N+1))
    c0 = cos(2*pi*(p*p-p-mpf(1)/16))/cos(2*pi*p)
    rt = (-1)**(N+1)*a**(-0.5)*c0
    true = abs(siegelz(t) - main - rt)
    return [float(x*k) for x in (E1, E2, E3, E4)], float(true*k)
for N in [int(x) for x in sys.argv[1].split(',')]:
    for p in [0.05, 0.2, 0.35, 0.5, 0.65, 0.8, 0.95]:
        e, tr = pieces(N, p)
        print(N, p, 'E1..E4*a^1.5', [round(x,3) for x in e], 'sum', round(sum(e),3), 'true', round(tr,3), flush=True)
