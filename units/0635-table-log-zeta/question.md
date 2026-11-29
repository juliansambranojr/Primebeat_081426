> Source: session transcript, 2026-11-28, session 7d67eb5d

The goal, stated before the loop:

> I think you should run the loop until we are done. 60 sec

The pinned statements, from `lean_stage3/Stage3/TableLogZeta.lean`:

```
theorem logMul_lz :
    LSeries.logMul (fun n => (TablePiR.lz n : ℂ)) = fun n => (Λ n : ℂ) := by
```

```
theorem zeta_mul_exp_eq_one {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s) = 1 := by
```

```
theorem exp_LSeries_lz {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n => (TablePiR.lz n : ℂ)) s) = riemannZeta s := by
```
