> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian named this as one of three candidates for the smallest missing fact:

> the identity Λ(1/2 + t i) = ‖Gammaℝ(1/2 + t i)‖ · Z(t)

On moving the work into the tree:

> Take evrything out the scratch it should be in the tree cause all the mistakes should be accounted for

From `lean_stage3/Stage3/BandPolar.lean`, the pinned statements:

```
theorem gammaR_polar (t : ℝ) :
    Gammaℝ (1 / 2 + t * I)
      = (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ) * exp (I * (Stage3.phaseTheta t : ℂ)) := by
```

```
theorem lineRe_eq (t : ℝ) :
    BandMargin.lineRe t = ‖Gammaℝ (1 / 2 + t * I)‖
      * (exp (I * (Stage3.phaseTheta t : ℂ)) * riemannZeta (1 / 2 + t * I)).re := by
```

