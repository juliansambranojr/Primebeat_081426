> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's target:

> Prove WobbleSqrt, the one open line of lean_stage3/design/table_to_proof.md, with no use of the Riemann hypothesis.

and the step the file names, in his words:

> write the wobble as the error of the truncation at its own band.

On moving the work into the tree:

> Take evrything out the scratch it should be in the tree cause all the mistakes should be accounted for

From `run/band.py`:

```
# The wobble as the error of the truncation at its own band.
# Band M: heights 2 pi M^2 <= t < 2 pi (M+1)^2. The truncation there is the main sum of M terms,
#   Z_M(t) = 2 sum_{n<=M} n^(-1/2) cos(theta(t) - t log n),      Z(t) = Z_M(t) + R_M(t).
# For each band: the zeros of zeta (mpmath.zetazero), the real zeros of Z_M inside the band, their matching,
```
