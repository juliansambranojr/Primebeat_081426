# Exploratory: global run with F = zTrunc(floor sqrt(t/2pi)) and points = local extrema of zTrunc M inside band M,
# NO band ends, bands 1..8 only (t < 2*pi*81). Count sign changes vs zeros, and margin |Z - F| < |F|.
import mpmath as mp
mp.mp.dps = 30
pi = mp.pi
HI = 2*pi*81

def zt(M, t):
    s = 0
    for n in range(1, M+1):
        s += mp.cos(mp.siegeltheta(t) - t*mp.log(n))/mp.sqrt(n)
    a = mp.sqrt(t/(2*pi)); p = a - M
    c = mp.cos(2*pi*p)
    c0 = 0 if abs(c) < mp.mpf('1e-25') else mp.cos(2*pi*(p*p - p - mp.mpf(1)/16))/c
    return 2*s + (-1)**(M+1)*(t/(2*pi))**(-mp.mpf(1)/4)*c0

pts = []
for M in range(1, 9):
    lo, hi = 2*pi*M*M, (2*pi*(M+1)**2 if M < 8 else 2*pi*mp.mpf("80.5"))
    N = 1500
    xs = [lo + (hi-lo)*k/N for k in range(N+1)]
    ys = [zt(M, x) for x in xs]
    for k in range(1, N):
        if (ys[k]-ys[k-1])*(ys[k+1]-ys[k]) < 0:
            # refine extremum by golden search on derivative sign
            a, b = xs[k-1], xs[k+1]
            f = (lambda x, M=M: -zt(M, x)) if ys[k] > ys[k-1] else (lambda x, M=M: zt(M, x))
            for _ in range(60):
                m1 = a + (b-a)*0.382; m2 = a + (b-a)*0.618
                if f(m1) < f(m2): b = m2
                else: a = m1
            x = (a+b)/2
            pts.append((M, x, zt(M, x)))
signs = 0
fails = []
for i, (M, x, F) in enumerate(pts):
    Z = mp.siegelz(x)
    if not abs(Z - F) < abs(F): fails.append((M, float(x), float(F), float(Z)))
    if i and pts[i-1][2]*F < 0: signs += 1
t0, tl = pts[0][1], pts[-1][1]
nz = mp.nzeros(tl) - mp.nzeros(t0)
print("points", len(pts), "first", float(t0), "last", float(tl))
print("sign changes", signs, "zeros in (t0,tlast]", nz, "zeros below t0", mp.nzeros(t0))
print("margin fails", fails)
# which consecutive pairs straddle a band boundary, and their F values
for i in range(1, len(pts)):
    if pts[i][0] != pts[i-1][0]:
        print("cross", pts[i-1][0], "->", pts[i][0], float(pts[i-1][1]), float(pts[i-1][2]), float(pts[i][1]), float(pts[i][2]))
