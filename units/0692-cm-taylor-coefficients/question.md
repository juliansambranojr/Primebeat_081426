> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian, after I returned with a design file in place of work:

> Keep going. Just cause you found a design file doesn't achieve the goal

On moving the work into the tree:

> Take evrything out the scratch it should be in the tree cause all the mistakes should be accounted for

From `run/hurwitz.py`:

```
# Hurwitz numbers H_n (the lemniscate, K = Q(i)): size against divisibility at the inert primes p = 3 mod 4.
# wp(z) = z^-2 + sum_{k>=2} c_k z^(2k-2), wp'^2 = 4 wp^3 - 4 wp (g2 = 4, g3 = 0): c_2 = 1/5, c_3 = 0,
# c_k = 3/((2k+1)(k-3)) * sum_{m=2}^{k-2} c_m c_{k-m}.   H_n = c_{2n} * 4n * (4n-2)! / 2^(4n).
# The jet: D_n = (4n-2)! * c_{2n} = 2^(4n) H_n / (4n), the (4n-2)-th Taylor coefficient times its factorial.
```
