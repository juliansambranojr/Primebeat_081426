---
id: 0676
date: 2026-11-30
type: decision
title: "How far Legendre's formula in the kernel reaches on the pi list: a row's build grows about 1.86 times per row, so rows 26 to 28 cost hours each, row 30 days, row 35 months, and rows to 92 are out of reach; the pi list past about row 30 needs a theorem, not a computation"
refs: [lean/Census25.lean::StmtPiData26, lean/MeisselLehmer.lean::meissel_lehmer]
supersedes: []
follows: 0675
context: Julian's overnight queue, item A2 (notes/QUEUE_2026-11-30.md), toward "the table has only 4 zeros until infinity"; sized from unit 0623's fresh builds of rows 24 and 25; no new build
sealed: false
---

**Question.** How far can the π list `π(2^n)` be proved in the kernel by Legendre's formula, one term per file, toward `Census25.StmtPiData26` (rows twenty-six to ninety-two)?

**What ran.** One script, `run/reach.py`, through `run/run.sh` and `lab run`. It reads the per-term build times of the fresh builds in unit 0623: row twenty-four from its first build, row twenty-five from its third. Each time includes lake's startup. It takes the growth of a row's total from row twenty-four to row twenty-five and extends it row by row. Memory is not modelled.

**The two rows.** Row twenty-four has `reach.row24.terms` 550 term files at a mean of `reach.row24.mean` 10.23 seconds. Row twenty-five has `reach.row25.terms` 887 at `reach.row25.mean` 11.77 seconds. A row's total grows `reach.growth_per_row` 1.855 times per row: more terms, each a little slower. A term's count is about the number of primes below `2^(n/2)`, `reach.primes_below_sqrt.26` 909 at row twenty-six.

**The reach.** Extended at that growth, row twenty-six costs `reach.projected.26.hours` 5.4 hours, row twenty-eight `reach.projected.28.hours` 18.5 hours, row thirty `reach.projected.30.days` 2.66 days and row thirty-five `reach.projected.35.days` 58.4 days. Row ninety-two costs about ten to the power `reach.log10_days_92` 17.1 days. Unit 0623 also records one block that passed thirteen gigabytes of memory before the rows were split into one term per file.

**Other methods.** `MeisselLehmer.meissel_lehmer` is proved and cuts the terms to the primes below the cube root, but it has not been built into a row, so it is not sized here. From memory, not checked here: every known exact method for `π(x)` costs a power of `x`, so its cost also grows by a fixed factor per row.

**Decision.** Legendre's formula in the kernel reaches row twenty-eight in hours per row and row thirty in days. `StmtPiData26` cannot be met by this computation past about row thirty. For goal A, the cells that read rows thirty to ninety-two need a theorem in place of the π list. Unit 0621 found that the RH route reaches no cell below row fifty and only shallow cells above it, so those cells are open. Next for A2: build row twenty-six after the Census25 port, one lake process at a time. No outcome marked.
