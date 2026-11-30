import sys, math
sys.path.insert(0, "/private/tmp/claude-501/-Users-juliansambrano-GitHub-Primebeat-081426/7d67eb5d-2c2b-4b56-ae67-7289608347b2/scratchpad/patterns/E")
from common import *

# sanity: deterministic MR vs trial division on small n
for n in range(2, 20000):
    td = all(n % p for p in range(2, math.isqrt(n) + 1))
    assert is_prime(n) == td, n
# sanity: BPSW branch on known values above DET_LIMIT
assert is_prime(2**89 - 1)          # Mersenne prime M89
assert not is_prime(2**83 - 1)      # composite (167 | M83)
assert not is_prime(2**88 + 1)

LN2 = math.log(2)
rows = []
print("m | lo=2^(m-1)+1 prime | hi=2^m-1 prime | gap_lo=p_first-2^(m-1) | gap_hi=2^m-p_last | m*ln2 | gap_lo/(m ln2) | gap_hi/(m ln2) | method | zeros reading row")
for m in range(1, 93):
    a, b = 2 ** (m - 1), 2 ** m
    lo_n = a + 1
    hi_n = b - 1
    fer = is_prime(lo_n) if lo_n <= b else None
    mer = is_prime(hi_n) if hi_n > a else None  # m=1: 2^1-1=1 not in row
    # first prime > a
    p = a + 1
    while not is_prime(p):
        p += 1
    gl = p - a
    q = b
    while not is_prime(q):
        q -= 1
    gh = b - q
    assert a < p <= b and a < q <= b
    meth = "det13" if b < DET_LIMIT else "BPSW+MR25"
    ml = m * LN2
    zr = ",".join(zero_reading(m))
    rows.append((m, fer, mer, gl, gh, ml, meth, zr))
    print(f"{m} | {fer} | {mer} | {gl} | {gh} | {ml:.3f} | {gl/ml:.3f} | {gh/ml:.3f} | {meth} | {zr}")

print()
fer_rows = [r[0] for r in rows if r[1]]
mer_rows = [r[0] for r in rows if r[2]]
print("rows whose first number 2^(m-1)+1 is prime:", fer_rows, "count", len(fer_rows))
print("rows whose last odd 2^m-1 is prime:", mer_rows, "count", len(mer_rows))
print("rows with both edges prime:", [m for m in fer_rows if m in mer_rows])
print("row 1 = (1,2] holds only the number 2; its 'last odd' 1 is outside the row (marked None)")

gl = {r[0]: r[3] for r in rows}
gh = {r[0]: r[4] for r in rows}
ml = {r[0]: r[5] for r in rows}
print()
print("Baseline: prime density near 2^m is about 1/(m ln2) per integer, 2/(m ln2) per odd integer;")
print("mean gap about m ln2; a random odd near 2^m is prime with chance about 2/(m ln2).")
print("expected count of prime edges if edges were random odds, m=2..92 (each edge): %.3f" % sum(2/(m*LN2) for m in range(2, 93)))
print()
windows = {"(2,1)": (1, 2), "(4,1)": (3, 4), "(8,3)": (5, 8), "(20,6)": (14, 20)}
def summary(ms):
    ms = [m for m in ms if 1 <= m <= 92]
    f = sum(1 for m in ms if m in fer_rows)
    me = sum(1 for m in ms if m in mer_rows)
    mgl = sum(gl[m]/ml[m] for m in ms)/len(ms)
    mgh = sum(gh[m]/ml[m] for m in ms)/len(ms)
    return f"rows {ms[0]}..{ms[-1]} (n={len(ms)}): Fermat-edge {f}, Mersenne-edge {me}, mean gap_lo/(m ln2) {mgl:.3f}, mean gap_hi/(m ln2) {mgh:.3f}"
for z, (lo, hi) in windows.items():
    w = hi - lo + 1
    print(z, "reads", summary(list(range(lo, hi + 1))))
    if lo - w >= 1:
        print("   before:", summary(list(range(lo - w, lo))))
    else:
        print("   before:", "rows", list(range(max(1, lo - w), lo)) or "none")
    print("   after: ", summary(list(range(hi + 1, hi + 1 + w))))
print("all rows 1..92:", summary(list(range(1, 93))))
print("rows 21..92:", summary(list(range(21, 93))))
print("rows 1..20:", summary(list(range(1, 21))))
