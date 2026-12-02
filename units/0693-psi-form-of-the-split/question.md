> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's instruction at the time:

> Not yet. Prove the one piece left

On moving the work into the tree:

> Take evrything out the scratch it should be in the tree cause all the mistakes should be accounted for

From `run/psi_piece.py`:

```
# The one piece in psi form, on the real primes, x = 2^r.  psi(y) = sum of Lambda(q) over prime powers q <= y, r(y) = psi(y) - y.
# Exact (Chebyshev with the hyperbola cut at M = floor(sqrt x), Q = floor(x / M)):
#   log(x!) = sum_{m<=M} psi(x/m) + sum_{q<=Q} Lambda(q) floor(x/q) - M psi(Q)
# Parts, all from q <= x only:
#   W      = sum_{2<=m<=M} r(x/m) - x * int_Q^x r(u)/u^2 du        the sum over the points x/m minus its integral
```
