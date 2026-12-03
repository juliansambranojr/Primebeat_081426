import mpmath as mp
mp.mp.dps = 30
a, b = mp.mpf('7005.06'), mp.mpf('7005.11')
z1 = mp.findroot(mp.siegelz, mp.mpf('7005.0627'))
z2 = mp.findroot(mp.siegelz, mp.mpf('7005.1006'))
tm = mp.findroot(lambda t: mp.diff(mp.siegelz, t), (z1+z2)/2)
Zm = mp.siegelz(tm)
t = tm
M = int(mp.floor(mp.sqrt(t/(2*mp.pi))))
th = mp.siegeltheta(t)
main = 2*mp.fsum(mp.cos(th - t*mp.log(n))/mp.sqrt(n) for n in range(1, M+1))
p = mp.sqrt(t/(2*mp.pi)) - M
c0 = mp.cos(2*mp.pi*(p**2-p-mp.mpf(1)/16))/mp.cos(2*mp.pi*p)
rt = (-1)**(M+1)*(t/(2*mp.pi))**(-0.25)*c0
zt = main + rt
print('zeros', mp.nstr(z1,12), mp.nstr(z2,12), 'gap', mp.nstr(z2-z1,6))
print('extremum t', mp.nstr(tm,12), 'Z', mp.nstr(Zm,8))
print('M', M, 'zTrunc', mp.nstr(zt,8), '|Z-zTrunc|', mp.nstr(abs(Zm-zt),6))
print('Gabcke 0.127 t^-3/4', mp.nstr(0.127*t**(-0.75),6), 'bandHi^-3/4', mp.nstr((2*mp.pi*(M+1)**2)**(-0.75),6))
