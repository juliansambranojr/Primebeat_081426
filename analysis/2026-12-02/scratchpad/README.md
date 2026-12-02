# Session scratchpad, copied into the repo on 2026-12-02

Julian's instruction: log everything, so the repo is honest.

This folder is the scratchpad of one long Claude session (2026-11-27 to 2026-12-02), copied as it stood.
Everything here is exploratory. Nothing here is a verdict, a pinned theorem or a unit.

## What the files of 2026-12-02 are

The folder `ramp/` holds the Lean files written on 2026-12-02 for step 4, the bound on the rows of the table.
Step 4 is open. No file here closes it.

- Three files name the table's own objects (`tableFrom`, `rowN`, `cellResid`):
  `ramp/RowsMirror.lean`, `ramp/TableBackward.lean`, `ramp/SameTable2.lean`.
  The first two are restatements. The third splits the table over any labelling of the primes; it carries no bound.
- The other Lean files in `ramp/` hold none of the table's objects. They are about Alpöge's prime sum,
  a model power series (`HeightTwo.lean`), digit signs (`DigitSign.lean`) and valuations of products (`DetDiv.lean`).
- `ramp/RowsMirror.lean` ends at an open goal, the row bound in composite form.

## What was left out of the copy

- `guide_txt/` and `ihes_note/`: full texts of other authors' papers.
- `oeis/*.html`: pages of the OEIS site.
- `*.orig.lean`: copies of other projects' Lean files.
- `*.tgz`, `*.olean`, `__pycache__`: archives and build output.
- one symbolic link back into this repo.
- `corner-wt/results/` (three JSON files: O100 two-adic depths and power, O101 edge correlation power): the pre-commit hook freezes every `results/` folder, so they stay in the session scratchpad only.
