> Source: session transcript, 2026-11-29

After B9 was built and logged as unit 0648, Julian said:

> Keep going

The next block in `lean_stage3/design/table_side.md` was B10, whose first piece reads:

> B10.1 `principal_bound N`: `entireL (1 : DirichletCharacter ℂ N)` nonzero with `‖logDeriv‖ ≤ 2 l^25` on the region,

The closing theorem:

```
theorem rh_of_plain_table_zeta : RiemannHypothesis :=
  TablePrincipal.rh_of_principal fun N _ => principal_bound N
```
