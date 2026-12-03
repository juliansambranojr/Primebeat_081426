# Session scratchpad, copied into the repo on 2026-12-03

Julian's instruction: "log the scratch files so we don't lose them".

This folder is the scratchpad of the Claude session of 2026-12-03, copied as it stood.
Everything here is exploratory. Nothing here is a verdict, a pinned theorem or a unit.

## The goal of the session

The goal is the hypothesis of `TableLandauClose.rh_of_table`:
`TableLower.StmtRowsLower θ` for every θ in (1/2, 1).
`lean_stage3/design/table_side.md` B7.3 names it the one open statement of the table route.
No file here proves it.

## What the files are

Lean files. They import `lean_stage3` modules. Most end in `#print axioms`.

- `ScratchT17.lean`: the draft of block T17, now pinned as `Stage3/RoundSquare.lean` (commit 316059a4).
- `ScratchT18.lean`: the draft of block T18, now pinned as `Stage3/RoundPeriod.lean` (commit 85191a1b).
- `ChkT18.lean`: `#check` lines for the Mathlib names T18 uses.
- `ZeroInherit.lean`, `ZeroInheritCheck.lean`: drafts of block T16, now pinned as `Stage3/ZeroInherit.lean` (commit 0bfb14f6).
- `ScratchAlpoge.lean`: `RowPattern.pattern_and_slack`.
  At row n + k·D, the rounding sum is the rounding sum of row n plus the terms whose sets hold a prime that joined after row n.
  D is the order of 2 mod the odd primes of row n. It is an identity. It does not move the goal.
- `ScratchRowsHalfPlane.lean`: `RowsHalfPlane.rowsLower_of_zeroFree` and `rowsLower_of_sevenEighths`.
  A zero-free half-plane right of B gives `StmtRowsLower θ'` for every θ' > B.
  The 7/8 statement of OpenAI's `riemannZeta_ne_zero_of_seven_eighths_lt_re` is a hypothesis here.
  With it, the goal holds for θ > 7/8. The goal on (1/2, 7/8] stays open.

In the session, `#print axioms` gave propext, Classical.choice and Quot.sound for
`pattern_and_slack` and `rowsLower_of_sevenEighths`.

Python files. Each reads the π(2^n) table `units/0596-edge-diagonal/run/pi_2pow.txt`.

- `inherit.py`, `inherit.log`: the zero cells of the π table carried down the doublings, with the residual and wobble cells.
- `share/share.py`, `share/share.log`: the share of the pattern (netRounding of row 6) in the rounding sum at rows 18 to 54.
  The share falls from -7.5e-4 at row 18 to -8.2e-15 at row 54.
- `share/diff.py`, `share/diff.log`: newTerms minus smoothNet at rows 18 to 54, over √N.
  The ratio runs 0.1227, 0.0432, 0.0281, 0.0404. This difference is the wobble less a constant, so it is the goal again.
- `lehmer.py`: the Riemann-Siegel main term at the maximum of Z between two close zeros near t = 7005.1.

## What was left out of the copy

- `src/`: full texts of other authors' papers. They are listed by title and hash in `SOURCES_READ.md`.
- `oai_nonvanishing.lean`: a copy of an OpenAI file. Listed in `SOURCES_READ.md`.
- `oai_dirichlet_files.txt`: empty.

## Not here

The rebuild of OpenAI's 7/8 proof is in `lean_oai/` at the repo top. It is uncommitted.
