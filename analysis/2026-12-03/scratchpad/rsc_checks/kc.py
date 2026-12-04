import numpy as np
# closed elementary chain (a^{-3/2} units): near majorant over all r (Gaussian moments), far tangent, below lead
def Kc(N, p, kap, lam):
    a = N + p; t = 2*np.pi*a*a; A = 2*np.pi*(N+0.5); H = np.sqrt(2)*np.pi*(N+0.5)
    PG = (2*np.pi*a)**-0.5 * (2*np.pi)**-0.5
    d0 = 1-np.exp(-np.pi/2)
    r = np.linspace(-H-80, 250, 200001); dr = r[1]-r[0]
    c = np.pi*(1-2*p); R0 = kap*np.pi*a
    zmax = (R0 + np.pi)/(2*np.pi*a); m = 1/(1-zmax)
    U2 = r*r + np.sqrt(2)*r*c + c*c
    Ul = (U2 + lam*lam)/(2*lam)
    Gp = (m/a)*(Ul/(4*np.pi) + U2*Ul/(12*np.pi**2))
    expo = m*Ul/(4*np.pi*a) + m*U2*(R0+np.pi)/(12*np.pi**2*a)
    dexp = np.maximum(0,r)/np.sqrt(2)
    le = r*(4*p-1)/(2*np.sqrt(2)) - dexp - r*r/(4*np.pi)
    nearAll = np.sum(Gp*np.exp(np.minimum(expo+le,700)))*dr/d0
    f = lambda rr: t*np.arctan((rr/np.sqrt(2))/(A+rr/np.sqrt(2))) - N*rr/np.sqrt(2)
    fp = lambda rr: 2*H*t/((2*H+rr)**2 + rr**2) - N/np.sqrt(2)
    if not (fp(R0) < 0 and fp(-R0) > 0): return np.inf
    v = r/np.sqrt(2); X = np.abs(v + 1j*(A+v))
    pref = np.sqrt(2*np.pi*a/X)/(d0*np.exp(dexp))
    with np.errstate(all='ignore'):
        ex_tan = np.where(r > 0, np.exp(np.minimum(f(R0) + fp(R0)*(r-R0),700)), np.exp(np.minimum(f(-R0) + fp(-R0)*(r+R0),700)))*pref
    far = (np.abs(r) > R0) & (r >= -H)
    lead = np.exp(le)/d0
    farI = np.sum((ex_tan + lead)[far])*dr
    below = np.sum(lead[r < -H])*dr
    return PG*a**1.5*(nearAll + farI + below)
if __name__ == '__main__':
    import sys, json
    ps = np.linspace(0, 1, 41)
    out = {}
    for N in range(int(sys.argv[1]), int(sys.argv[2])+1):
        best = None
        for kap in [0.25, 0.3, 0.35, 0.42, 0.5]:
            for lam in [3, 4, 5, 6]:
                ks = [Kc(N, p, kap, lam) for p in ps]
                score = np.mean(ks)
                if best is None or score < best[0]: best = (score, kap, lam, ks)
        out[N] = dict(kap=best[1], lam=best[2], K=[float(k) for k in best[3]])
        print(N, best[1], best[2], 'K(p) min/mid/max', round(min(best[3]),3), round(best[3][20],3), round(max(best[3]),3), flush=True)
    json.dump(out, open(sys.argv[3], 'w'))
