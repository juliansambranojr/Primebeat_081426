> Source: session transcript, 2026-12-03

Julian, on whether block T16 is the exact repeats that unit 0598 names:

> back it

then:

> log it

From `units/0598-offline-gain/unit.md`:

```
An argument through the table that rules out an offline zero needs more than amplification: the cells' integrality, the exact repeats at the four zeros, or cancellation among the on-line zeros.
```

From `lean_stage3/Stage3/TablePort/Zeros.lean`:

```
theorem zero_iff_repeat (hf : IsTable f) (r : ℤ) (d : ℕ) :
    f r (d + 1) = 0 ↔ f r d = f (r - 1) d := by
```

From `lean_stage3/Stage3/TablePort/ZerosStencil.lean`:

```
theorem repeat_iff_wings (N : ℤ → ℤ) (r : ℤ) (d : ℕ) :
    Construction.tableFrom N r d = Construction.tableFrom N (r - 1) d
      ↔ wingPlus (d + 1) (fun k => N (r - k)) = wingMinus (d + 1) (fun k => N (r - k)) := by
```

From `lean_stage3/Stage3/ZeroInherit.lean`:

```
  rw [hrow, tableFrom_diff, Zeros.tableFrom_eq_stencil, Zeros.stencil] at hz
```
