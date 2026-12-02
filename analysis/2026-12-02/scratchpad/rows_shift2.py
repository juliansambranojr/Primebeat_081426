"""EXPLORATORY. The table's exact cancellation: (E - 2) kills 2^m (fwdDiff_iter_two: Δ fixes 2^m).
Rows N_m = pi(2^m) - pi(2^(m-1)); T_m = N_{m+1} - 2 N_m, an integer.
Prints T_m against the Li part L_m = (E - 2) of the Li row, and the residual (T_m - L_m) / 2^(m/2)."""
import sys, mpmath
mpmath.mp.dps = 40
pi = [int(x) for x in open(sys.argv[1])]; two = mpmath.mpf(2)
N = {m: pi[m]-pi[m-1] for m in range(2, len(pi))}
L = {m: mpmath.li(two**m) - mpmath.li(two**(m-1)) for m in N}
rows = range(10, max(N))
T = {m: N[m+1]-2*N[m] for m in rows}; LT = {m: L[m+1]-2*L[m] for m in rows}
w = {m: float((T[m]-LT[m]) / two**(mpmath.mpf(m)/2)) for m in rows}
print("T_m / N_m at m = 20, 40, 60, 80:", ", ".join("%.4f" % (T[m]/N[m]) for m in (20,40,60,80)))
print("Li part / Li row at the same m:", ", ".join("%.4f" % float(LT[m]/L[m]) for m in (20,40,60,80)))
print("residual (T - L)/2^(m/2): min %.4f at %d, max %.4f at %d" % (min(w.values()), min(w,key=w.get), max(w.values()), max(w,key=w.get)))
print("row residual from below without (E-2), same rows: see rows_below.py (0.0755 from row 10)")
