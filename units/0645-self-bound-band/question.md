> Source: session transcript, 2026-11-29

Proposed after the candidate search: size the self-bound identity on the table, with `N` chosen so row `r` carries `2^(r/2)` copies, and measure whether the other rows' combined residual stays flat as the count grows. Julian answered:

> Yes log it and run it

From `run/band.py`, the band and the two sides:

```
    Fp, Fh = part_sum(N, 1, K1 - 1)
    Bp, Bh = part_sum(N, K1, K2 - 1)
    Pp, Ph = part_sum(N, K2, N)
```
