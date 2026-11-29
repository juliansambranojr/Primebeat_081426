> Source: session transcript, 2026-11-29

Julian asked:

> Now open the composite and prom static table and search the whole table for patterns inside and from the outside, then look at both tables together as one object and do another pattern analysis

Asked whether to log the pattern pass and the candidate list as units, and to run the self-bound sizing:

> Yes log it and run it

From `run/tables.py`, the frontier, the first depth whose share leaves the band:

```
        if not (0 <= P[r, d] <= T[r, d]):
            front[r] = d; break
```
