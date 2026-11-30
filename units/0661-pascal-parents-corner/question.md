> Source: session transcript, 2026-11-29

After block B13's second round left the corner open, Julian asked:

> But every corner is pascal so can we make an argument about it never deviates from its surrounding cells which extrapolates outward to infinity?

The scratch run answered it, and Julian said:

> Log it

From `run/parents.py`:

```
# Each cell is its left neighbour plus the cell one depth below:
# T(r,d) = T(r-1,d) + T(r,d+1). Where those two parents share a sign the cell is not 0.
```
