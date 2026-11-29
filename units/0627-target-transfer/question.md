> Source: session transcript, 2026-11-28, session 7d67eb5d

The goal, stated before the loop:

> It can use parts of alpoge's proof but it has to make sense for our path.

Then:

> I think you should run the loop until we are done. 60 sec

Then, asked of the design:

> In b6.1 the only module that can be built right now?

From `lean_stage3/Stage3/TargetTransfer.lean`, the pinned statements:

```
theorem windowBound_of_transfer {θ : ℝ} (hθ1 : 1 / 2 < θ) (hθ2 : θ < 1)
    (hT : StmtTransfer) (hL : StmtGLogSaving) :
    ∃ C : ℝ, LandauWindow.WindowBound θ 1 C := by
```

```
theorem target_of_transfer (hT : StmtTransfer) (hL : StmtGLogSaving) : Stage3.Target := by
```

```
theorem rh_of_transfer (hT : StmtTransfer) (hL : StmtGLogSaving) : RiemannHypothesis :=
```

And the two leaves they take:

```
def StmtTransfer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ x₁ : ℝ, 1 ≤ x₁ ∧ x ^ c ≤ Real.log x₁ ∧
      LandauWindow.G x ≤ K * x ^ ((1 : ℝ) / 2 + ε)
        + x ^ (1 + ε) * (|LandauWindow.G x₁| / x₁)
```

```
def StmtGLogSaving : Prop :=
  ∀ B : ℝ, 0 < B → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    |LandauWindow.G y| ≤ y / Real.log y ^ B
```
