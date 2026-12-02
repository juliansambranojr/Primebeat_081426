# EXPLORATORY. Do the table's rows obey a linear rule that ties each row to the rows before it?
# e(m) = (pi(2^m) - R(2^m)) * m*log2 / 2^(m/2), R = Riemann's count. Fit e(m) = sum_{j=1..p} c_j e(m-j) on rows
# [lo, split], predict rows (split, 92] one step ahead and free-running; roots of the rule: modulus and angle.
import sys, numpy as np, mpmath as mp
mp.mp.dps = 60
pi = [int(l.split()[-1]) for l in open(sys.argv[1]) if l.strip()]
def R(x):
    s = mp.mpf(0)
    for n in range(1, 200):
        mu = int(mp.moebius(n)) if hasattr(mp,'moebius') else None
        if mu is None: break
        if mu: 
            y = mp.mpf(x)**(mp.mpf(1)/n)
            if y < 1.0000001: break
            s += mp.mpf(mu)/n*mp.li(y)
    return s
def mob(n):
    m=1; k=n; p=2
    while p*p<=k:
        if k%p==0:
            k//=p
            if k%p==0: return 0
            m=-m
        p+=1
    if k>1: m=-m
    return m
def R2(x):
    s=mp.mpf(0); lx=mp.log(x)
    # Gram series
    s=mp.mpf(1); term=mp.mpf(1)
    for k in range(1,400):
        term*=lx/k
        s+=term/(k*mp.zeta(k+1))
    return s
e=[None]*93
for m in range(8,93):
    x=mp.mpf(2)**m
    e[m]=float((pi[m]-R2(x))*m*mp.log(2)/mp.sqrt(x))
print("e rows 8..92: min %.4f max %.4f rms %.4f"%(min(e[8:]),max(e[8:]),np.sqrt(np.mean(np.square(e[8:])))))
print("e(20..30):"," ".join("%.3f"%v for v in e[20:31]))
gam=[14.134725,21.022040,25.010858,30.424876,32.935062,37.586178,40.918719,43.327073,48.005151,49.773832]
L=np.log(2)
print("zero angles gamma*log2 mod 2pi:"," ".join("%.3f"%((g*L)%(2*np.pi)) for g in gam))
lo=12
for split in (60,70):
  for p in (4,8,12,16):
    A=np.array([[e[m-j] for j in range(1,p+1)] for m in range(lo+p,split+1)]); b=np.array([e[m] for m in range(lo+p,split+1)])
    c,res,rk,sv=np.linalg.lstsq(A,b,rcond=None)
    fit=np.sqrt(np.mean((A@c-b)**2))
    one=np.sqrt(np.mean([(e[m]-sum(c[j-1]*e[m-j] for j in range(1,p+1)))**2 for m in range(split+1,93)]))
    f=e[:split+1]+[0]*(92-split)
    for m in range(split+1,93): f[m]=sum(c[j-1]*f[m-j] for j in range(1,p+1))
    free=np.sqrt(np.mean([(e[m]-f[m])**2 for m in range(split+1,93)]))
    base=np.sqrt(np.mean([e[m]**2 for m in range(split+1,93)]))
    rts=np.roots(np.concatenate(([1],-c)))
    top=sorted(rts,key=lambda z:-abs(z))[:6]
    print("split %d p %2d fit_rms %.4f one_step_rms %.4f free_rms %.4f rms_of_e %.4f max|root| %.3f roots(mod,ang): %s"%(split,p,fit,one,free,base,max(abs(rts))," ".join("(%.3f,%.3f)"%(abs(z),abs(np.angle(z))) for z in top)))
# control: shuffle e
rng=np.random.default_rng(1); es=e[:]; body=es[12:]; rng.shuffle(body); es[12:]=body
p=8; split=70
A=np.array([[es[m-j] for j in range(1,p+1)] for m in range(lo+p,split+1)]); b=np.array([es[m] for m in range(lo+p,split+1)])
c=np.linalg.lstsq(A,b,rcond=None)[0]
one=np.sqrt(np.mean([(es[m]-sum(c[j-1]*es[m-j] for j in range(1,p+1)))**2 for m in range(split+1,93)]))
print("control shuffled p 8 split 70 one_step_rms %.4f"%one)
