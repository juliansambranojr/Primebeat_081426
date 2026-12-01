> Source: session transcript, 2026-12-01, session 7d67eb5d

From the side chat Julian pasted, on the run that moves toward a proof:

> Write the forced count at x as an exact sum over m of the counts in the unit windows that hold x/m.

> Check that identity on the real table rows, with the real primes. It needs no fake system.

Then, on logging:

> Write the units you offered before and we will come back to this

From `run/hyper.py`:

```
# The exact split of the integers up to x by largest prime factor, on the real primes, x = 2^r.
#   floor(x) = 1 + [pi(x) - pi(sqrt x)] + A(x) + B(x)
#   A(x) = sum_{2 <= m <= sqrt x} [pi(x/m) - pi(sqrt x)]   composites m*p with p > sqrt x (then m < p, one way each)
#   B(x) = Psi(x, sqrt x) - 1                              integers n >= 2 whose prime factors are all <= sqrt x
# B is computed independently (a sieve of log sums) up to r = RB; the identity is then checked as integers.
```
