> Source: session transcript, 2026-11-29

After unit 0655 the answer laid out B12a (RH through the cells, at every depth) and B12b ((20,6) from the chain). Julian said:

> B12a then B12b

After B12a broke at design, the answer asked:

> 1. Build B12a as the round trip through the far rows.
> 2. Skip B12a and go straight to B12b.

Julian said:

> To both

The theorem from row 80:

```
theorem ne_zero_from_80 {r : ℤ} (hr : 80 ≤ r) :
    Construction.tableFrom TableRoute.rowN r 6 ≠ 0 :=
  TableRoute.cell_ne_zero_of_RH TableCells.rh_through_depth_six hr
```
