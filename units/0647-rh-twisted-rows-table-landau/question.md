> Source: session transcript, 2026-11-29

Path 1 closed with the RH proof's criterion. Julian asked:

> Is the port for path 2?

and then:

> Finish path 2

The one changed line of the criterion, in `TableCriterion.lean`:

```
  have h_landau : r ρ = 0 := TablePolar.landau h_polar (by linarith) h_nonneg h_exp hρ_re
```

Logged when Julian said:

> Log the units first and commit
