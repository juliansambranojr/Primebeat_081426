> Source: session transcript, 2026-12-01, session 7d67eb5d

From the side chat Julian pasted, after the reply that stopped at the push that changes direction:

> The next piece of work is the push that changes direction, and nobody has tried it yet, including me.

Then, on logging:

> Write the units you offered before and we will come back to this

From `run/aim2.py`:

```
# Aimed adversary with repair. Same placement rule as aim.py. When a later window's forced count is negative, the aimed
# windows that have a product m*p inside it (m a system integer) are returned to the smooth placement (banned), and the
# whole system is rebuilt. If a negative window has no aimed source, the aimed windows of the latest earlier row are banned.
# Stops when the system is feasible to row Rtot. Reports pi(2^Rt) against the smooth baseline (phimax = 0) and the real count.
```
