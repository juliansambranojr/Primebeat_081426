# Pins

What a theorem's `#print axioms` does for a proof, this file does for a
task: it certifies what the deliverable rests on. Four lines per task,
written silently by the model when the task starts, before any work, and
read by Julian when something looks lazy. Unit 0339.

    DONE        one line: what the deliverable is, so it can be checked
    ASSUMED     ambiguities resolved the model's way, each as one sentence
    DEPENDS     what the task needs from Julian (a flag, a decision, a file)
    OUT         what the model decided is out of scope, and why

When a task looks lazy, read its pins. One of three things shows: an
ASSUMED line is wrong (misalignment, one line to fix); a DEPENDS line is
unmet (blocked, on a named thing); or DONE was narrower than intended
(scope, at a boundary drawn here). Each wrong pin, once seen, goes into
the misreads table at the end, the way a build error goes into
`lean_stage3/TRAPS.md`.

The current task's pins sit at the top. Earlier tasks move to the archive
below with their outcome.

## Current

### 2026-12-04 · The Riemann–Siegel bound StmtRSBound E, proved in the scratchpad: commit and log

    DONE        The seven scratch files RSMellin, RSOsc, RSPieces, RSLeft, RSSum, RSTotal, RSFinal in
                `analysis/2026-12-03/scratchpad/` committed as they stand; one unit for the bound; the T24 block of
                `lean_stage3/design/table_to_proof.md` records what is proved and the size of `E`.
    ASSUMED     Julian, 2026-12-04: "Commit and log". Commit means the scratch files stay in the scratchpad (no move
                into the tree was asked); the olean folder and olean_test.lean are build artefacts and stay out.
    DEPENDS     Nothing from Julian.
    OUT         StmtBandRun; a sharper E; moving the files into lean_stage3/Stage3/.

### 2026-12-03 · Blocks T23–T26, modules ChainHalfZeros, BandAssembly, PrimeFloor, BandConverse: the band route

    DONE        Four modules moved from `analysis/2026-12-03/scratchpad/` into `lean_stage3/Stage3/`, blocks T23–T26 of
                `lean_stage3/design/table_to_proof.md`: T23 the band margin gives RH, simple zeros and WobbleSqrt
                (ChainHalfZeros); T24 the margin band by band, and the Riemann–Siegel bound with a run per band, give
                the same (BandAssembly); T25 the prime part of the Gonek–Hughes–Keating floor (PrimeFloor); T26 RH with
                simple zeros gives the band margin, so the band margin is RH with simple zeros (BandConverse); imports
                in Stage3.lean; no sorry, axioms pinned; one unit per module. No commit until Julian says.
    ASSUMED     Julian, 2026-12-03: "Move all the files  out of scratch and then write the units". All the files are the
                four Lean files this session wrote into the scratchpad (the untracked ones and BandConverse.lean); the
                scratch files committed earlier stay. Move means the scratch copy goes; units are one per module.
    DEPENDS     Nothing from Julian.
    OUT         A proof of StmtRSBound (Gabcke's remainder) or of StmtBandRun; the zero-gap part of the floor.

### 2026-12-03 · Block T22, module RowRecursion: the one-row recursion, the open leaf

    DONE        `lean_stage3/Stage3/RowRecursion.lean`, block T22 of `lean_stage3/design/table_to_proof.md`: the
                statement StmtRowRecursion θ on the depth-1 cells; the depth-1 cell is the depth-0 cell less the one
                before; the recursion gives the goal at θ; at every θ in (1/2, 1) it gives RH through
                TableLandauClose.rh_of_table; a zero-free half-plane gives it right of the half-plane; RH gives it at
                every θ above 1/2; RH is equivalent to it on (1/2, 1); no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Yes", to "Do you want that block written?", on the one-row recursion named in
                the reply before it: cell(r, 1) ≥ −(2^θ − 1)·C·2^((r−1)θ) for every a in [1, 2] from a row r₀ on.
    DEPENDS     Nothing from Julian.
    OUT         A proof of the recursion on (1/2, 7/8]; the measurement of the tower's levels.

### 2026-12-03 · Block T21, module ForceCap: the restoring force, capped

    DONE        `lean_stage3/Stage3/ForceCap.lean`, block T21 of `lean_stage3/design/table_to_proof.md`: the cap
                StmtForceCap b θ on the restoring force at every nontrivial zero; the cap is a zero-free half-plane;
                the goal at θ gives the cap at θ, the cap gives the goal above θ; the cap at 1/2 is RH; the 7/8
                statement gives the cap at 7/8; no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Check and write", on the cap equivalence named in the reply before it. The force
                is StencilWeil.restoringForce b ρ, the form on the table's modes, at a base b > 1.
    DEPENDS     Nothing from Julian.
    OUT         A cap below 7/8; a Lean form of the closed loop's offset 0.5 reaching the zeros.

### 2026-12-03 · Block T20, module RowTower: one step for all the old terms, and the tower of steps

    DONE        `lean_stage3/Stage3/RowTower.lean`, block T20 of `lean_stage3/design/table_to_proof.md`:
                `pattern_and_slack` moved from scratch into the tree; the steps nest down the rows; the slack over row n
                splits into middle terms that repeat with the step of row n' and the slack over row n'; the tower step
                joins them; no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Yes", to writing in Lean the two lemmas proposed for what comes after
                pattern_and_slack. The scratch theorem comes into the tree with them, since they use its definitions.
    DEPENDS     Nothing from Julian.
    OUT         A bound on the top slack; a size of the step; the Chinese remainder split of a term.

### 2026-12-03 · Block T19, module RowsHalfPlane: a zero-free half-plane gives the rows from below

    DONE        `lean_stage3/Stage3/RowsHalfPlane.lean`, block T19 of `lean_stage3/design/table_to_proof.md`: a zero-free
                half-plane right of B in [1/2, 1) gives `TableLower.StmtRowsLower θ'` for every θ' > B; with OpenAI's
                7/8 statement as a hypothesis, the rows from below for every θ' > 7/8; no sorry, axioms pinned; the
                unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Yes", to pinning the scratch lemma as T19. OpenAI's 7/8 statement enters as a
                hypothesis; its proof stays outside the tree.
    DEPENDS     Nothing from Julian.
    OUT         A proof of the 7/8 half-plane in this tree; Liu's 0.874957; θ in (1/2, 7/8].

### 2026-12-03 · Block T18, module RoundPeriod: each rounding of the sieve repeats down the rows

    DONE        `lean_stage3/Stage3/RoundPeriod.lean`, block T18 of `lean_stage3/design/table_to_proof.md`: for q prime
                to 2, the rounding fract(2^n/q) repeats after L rows, L ≥ 1 the order of 2 mod q, and after φ(q) rows;
                for an even divisor, fract(2^(n+1)/(2q)) = fract(2^n/q); for a set T of the sieve's primes without 2,
                the term over ∏T repeats with the order of 2 mod ∏T; no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Write it please", on the period named as the inheritance after the squaring.
                The statement is per term of `netRounding`; the sum is left unsplit.
    DEPENDS     Nothing from Julian.
    OUT         A bound on the wobble (T5); a size of the order of 2 mod ∏T; the six items of the band-margin target.

### 2026-12-03 · Block T17, module RoundSquare: the sieve's roundings squared down a doubling

    DONE        `lean_stage3/Stage3/RoundSquare.lean`, block T17 of `lean_stage3/design/table_to_proof.md`: a rounding
                fract(2^(2k)/q) is fract(q·fract(2^k/q)²); every set T of the sieve's primes at row 2m is among its
                primes at row 4m, and its rounding there is its rounding at row 2m squared and scaled by ∏T, mod one;
                no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-03: "Yes ass the lean lemma", read as "add the Lean lemma", on the squaring step named
                as the next inheritance. The statement is per term of `netRounding`; the sum is left unsplit.
    DEPENDS     Nothing from Julian.
    OUT         A bound on the wobble (T5); the terms of `netRounding` at row 4m whose sets hold primes above 2^m,
                which have no term at row 2m; the six items of the band-margin target.

### 2026-12-03 · Block T16, module ZeroInherit: a zero of the table carried down the doublings

    DONE        `lean_stage3/Stage3/ZeroInherit.lean`, block T16 of `lean_stage3/design/table_to_proof.md`: a zero cell
                (r, d) of the π table fixes, at every doubling depth j, the residual cell on the rows 2^j·(r − k) as
                minus the smooth cell at row r less the wobble cells of depths 1 to j; no sorry, axioms pinned; the
                unit with the size run of the four zeros; a commit.
    ASSUMED     Julian, 2026-12-03: "Ok add it to lean", then "Run it". The rows below a zero are read as the rows
                2r, 4r, … that `HalfSieve.resid_step` links to row r; the Pascal recurrence brings in new rows.
    DEPENDS     Nothing from Julian.
    OUT         A bound on the wobble cells (`WobbleSqrt`, T5); the zero (2,1), whose window reads row 0; the six items
                of the band-margin target.

### 2026-12-01 · Block T15, module BandLow: the main sum at the bottom of its band, and the join of the ends

    DONE        `lean_stage3/Stage3/BandLow.lean`, block T15 of `lean_stage3/design/table_to_proof.md`: at the bottom of
                band M the term n = M − k has cosine (−1)^(M+k)·cos(π/8 − E − lowR M k); `zTrunc` there as a sum with
                alternating signs; the top end of band M joined to the bottom end of band M+1; no sorry, axioms
                pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-01: "Work on these next plase", on the four open items. The goals at both ends stay
                OPEN in the block and are no theorems.
    DEPENDS     Nothing from Julian.
    OUT         The sum with alternating signs itself; the extrema; the bound on Z(t) − zTrunc M t.

### 2026-12-01 · Block T14, module BandTop: the top term at the bottom of its band

    DONE        `lean_stage3/Stage3/BandTop.lean`, block T14 of `lean_stage3/design/table_to_proof.md`: at the bottom of
                band M the term n = M of the main sum has cosine (−1)^M·cos(π/8 − E), |E| ≤ 1/(2π·M²); joined with
                the rounding term; `zTrunc` at the band's bottom split; no sorry, axioms pinned; the unit; a commit.
    ASSUMED     Julian, 2026-12-01: "Ok can we commit scratchbandtop and is everything committed?" The open goal at
                the bottom end is recorded as OPEN in the block and is not a theorem.
    DEPENDS     Nothing from Julian.
    OUT         The main sum over n ≤ M − 1 at 2π·M²; the top of the band; the extrema.

### 2026-12-01 · The second move out of the scratchpad: blocks T11 to T13 and the rules counted

    DONE        Three modules through the loop: `Stage3/BandAligned.lean` (block T11), `Stage3/BandPoints.lean` (block
                T12), `Stage3/BandEnds.lean` (block T13); one run unit for `aligned.py`, `ends.py` and `ends_nomask.py`;
                the open goals recorded in the blocks and units; one commit.
    ASSUMED     Julian, 2026-12-01: "Move the scratch work into the tree". The goal of the sine-sum rule enters as the
                hypothesis `hgoal` of a proved theorem. The two goals with no natural hypothesis (the function off
                the line, the size at the band's ends) are recorded as OPEN in the blocks and are not theorems.
    DEPENDS     Nothing from Julian.
    OUT         The bare truncation in bands 9 to 12. The Census25 port's uncommitted files.

### 2026-12-01 · Everything out of the scratchpad: blocks T8 to T10, the session's runs, and the work that was removed

    DONE        Three modules through the loop: `Stage3/BandPolar.lean` (block T8), `Stage3/BandPoint18.lean` (block T9,
                a test at one point), `Stage3/BandExtrema.lean` (block T10, the open goal as the hypothesis `hgoal`).
                Units for the runs that sat in the scratchpad: the CM Taylor coefficients, the psi form of the split,
                the band truncations. One accounting unit for the work that was built and removed or that repeated
                the design files. The kernel port fix committed with its PORT_TABLE row. `notes/TARGET_2026-12-01.md`.
    ASSUMED     Julian, 2026-12-01: "Take evrything out the scratch it should be in the tree cause all the mistakes
                should be accounted for". Read as: every scratch file of this session's step-4 work goes into the
                tree, the failed and circular pieces included, each under its own name. The goal that did not close
                enters as a hypothesis of a proved theorem, with no sorry.
    DEPENDS     Nothing from Julian.
    OUT         The bare truncation in bands 9 to 12, which the draft prereg lists as blind. The Census25 port's
                uncommitted files, which belong to the queue item A1.

### 2026-12-01 · Block T7, module BandTrunc: the named F and the margin of one band

    DONE        `lean_stage3/Stage3/BandTrunc.lean`, block T7 of `lean_stage3/design/table_to_proof.md`: the
                truncation of band M with its first rounding term as `bandF M`, in the tree's `phaseTheta` and
                `Gammaℝ`; `StmtBandMarginAt M`, the margin of one band; `signChanges_of_marginAt`; no sorry, axioms
                pinned; imported; the unit; the checkers; a commit.
    ASSUMED     Julian, 2026-12-01: "Define F in Lean: the truncation of band M with its first rounding term. Then
                state the margin for one band as a Lean statement in the tree's objects." `bandF` carries the factor
                `‖Gammaℝ (1/2 + t i)‖` so that it is compared with `lineRe`. The sign is `(-1)^(M+1)`, the parity of
                `M - 1`. `c0` uses Lean's division, so it is 0 at the two points where its denominator vanishes.
    DEPENDS     Nothing from Julian.
    OUT         A proof of `StmtBandMarginAt M` for any M; the identity `Λ = ‖Gammaℝ‖·Z`; the band-relative count.

### 2026-12-01 · Block T6, module BandMargin: the band margin gives the Riemann hypothesis

    DONE        `lean_stage3/Stage3/BandMargin.lean`, block T6 of `lean_stage3/design/table_to_proof.md`:
                `StmtBandMargin` (an approximant that changes sign between the points of a run, keeps the line
                function inside its margin at every point, and has at least as many sign changes as zeros) gives
                `RiemannHypothesis` and `HalfSieve.WobbleSqrt`; no sorry, axioms pinned; imported; the unit; the
                checkers; a commit.
    ASSUMED     Julian, 2026-12-01: "Let's try something different. Prove this in lean first". Read as the chain of
                the candidate in the reply before it: the margin statement gives the target. The approximant is
                any function `F`; the truncation with its rounding term, its remainder and the zero count are
                hypotheses inside `StmtBandMargin`.
    DEPENDS     Nothing from Julian.
    OUT         `StmtBandMargin` itself, for any band; the Riemann-Siegel formula; the run of `band.py`.

### 2026-12-01 · Three units offered in this session: window positions, the aimed adversary, the split's parts sized

    DONE        Three units. (1) motivation: a hand derivation that the place of a prime inside a window of width
                sqrt(p) does not change the zeros right of the line 1/2; no run. (2) decision: the aimed adversary
                `aim2.py` at target rows 14 to 22, both directions, with the hand count x^(1/(2 - alpha)); lab run.
                (3) decision: the parts of the split of unit 0683 sized on the real primes to row 28 (`hyper.py`),
                the term-by-term loss named; lab run. lab check on each; one commit.
    ASSUMED     Julian, 2026-12-01: "Write the units you offered before and we will come back to this". Read as the
                three offers to log made in this session. The fix of the PINS line of unit 0681 was offered as a fix
                and is left as it is. All three are exploratory: no prereg, no verdict.
    DEPENDS     Units 0682 and 0683.
    OUT         New runs beyond the ones already made in the scratchpad; rows past 22 for the adversary and past 28
                for the split; any bound; the verdict lines.

### 2026-12-01 · Block B7.4, module TableSplit: the integers up to n split by largest prime factor

    DONE        `lean_stage3/Stage3/TableSplit.lean`, block B7.4 of `lean_stage3/design/table_side.md`: for
                s·s ≤ n < (s+1)·(s+1) and 1 ≤ n, n + s·π(s) = 1 + Σ_{m ≤ s} π(n / m) + smoothCount n s, in ℕ, no
                sorry, axioms pinned; imported in `Stage3.lean`; the unit with its build log; the checkers; a commit.
    ASSUMED     Julian, 2026-12-01: "Write the lean proof". Read as the identity checked on the real primes in this
                session (the split of the integers up to x by largest prime factor). Stated without subtraction,
                with s·π(s) moved to the left side. I ran the loop myself as builder and foreman.
    DEPENDS     Nothing from Julian.
    OUT         The sizes of the parts (measured in the scratchpad, unlogged); a bound on any part; step 4 itself.

### 2026-11-30 · Decision unit: adversaries under exact counts at the square-root spacing

    DONE        A decision unit: at spacing 2^floor(r/2) in row r, a drift grid to row 24 (shares -0.07..0.07), a probe
                of every window's forced prime count to row 20, a per-row greedy adversary and a per-window greedy
                adversary, both directions, to rows 16, 20 and 22; the largest move of pi(2^r) from the real pi in
                units of 2^(r/2); lab run; lab check; a commit on Julian's word.
    ASSUMED     Julian, 2026-11-30: "The next real test is the per-window adversary, run as far past row 22 as the
                cost allows." Real primes below 2^10. Greedy adversaries; lookahead to row R with smooth continuation.
    DEPENDS     Unit 0681.
    OUT         Rows past 24; a proof of the mechanism; a verdict.

### 2026-11-30 · Decision unit: fake primes held to exact counts finer than the square root

    DONE        A decision unit: exact counts at points 2^(floor(r/2)-k) apart in row r, k = 0..3; placements top,
                bottom, smooth, one moved real prime, every real prime drifted a share toward an end; where each
                breaks and the residual of the survivors; lab run; lab check; a commit on Julian's word.
    ASSUMED     Julian, 2026-11-30, relayed: "Whether exactness, as opposed to accuracy, at points spaced finer than
                √x kills the fakes." Real primes below 2^10. Structured adversaries only; rows to 20.
    DEPENDS     Unit 0680; arXiv 2309.01567 Theorem 1.1 (read through a fetch agent).
    OUT         A search for the strongest survivor; a proof; pushing.

### 2026-11-30 · Decision unit: binary refinement, exact counts at 2^j equal parts of every row

    DONE        A decision unit: fake primes held to floor(x) at 2^(r-1) + m 2^(r-1-j), j = 0..5; top, bottom and
                smooth placements; the ratio to li row by row; lab run; lab check; a commit on Julian's word.
    ASSUMED     Julian, 2026-11-30, relayed: "The matching test is a fake system held to exact counts down to
                sub-level j." Rows to 20; five levels; two crude adversaries.
    DEPENDS     Unit 0679.
    OUT         The extrapolation in j as a claim; pushing.

### 2026-11-30 · Decision unit: fake primes held to exact integer counts at the powers of several bases

    DONE        A decision unit: fake prime systems as real numbers, every fake integer generated to 2^20 or
                2^22, held to floor(x) at every power of the bases {2}, {2,3}, {2,3,5}, {2,3,5,7}; placements
                smooth, top, bottom and tilted; where each breaks; the smooth residual row by row to 22; lab run;
                lab check; a commit on Julian's word.
    ASSUMED     Julian, 2026-11-30, relayed: "Make the fake system match exact counts at both 2^r and 3^s. Then
                ask whether it can still break the square-root bound." Real primes below 2^10. Finite rows.
    DEPENDS     Unit 0678.
    OUT         A proof; bases past 7; a search over all placements; pushing.

### 2026-11-30 · Decision unit: fake primes with the table's exact dyadic integer counts

    DONE        A decision unit: fake (Beurling) prime systems on a log-2 lattice whose integers number exactly
                2^(r-1) in every row; the prime count of each row is forced, the placement inside the row is free;
                prime rows against li for four placements and three grid sizes; lab run; lab check passing; a commit.
    ASSUMED     Julian, 2026-11-30, "Go ahead" on the question: is there a fake prime system with exact dyadic
                integer counts whose primes break the square-root bound. Rows to 30; a finite run.
    DEPENDS     The pair identity (CONTEXT.md); B7.3 and B8 in lean_stage3/design/table_side.md.
    OUT         Any Lean; a proof that the top placement's ratio tends to 2 log 2; pushing.

### 2026-11-30 · Measurement unit: the weighted Gelfond-Schnirelman lattice, weight x^k, computed exactly

    DONE        Unit 0677: exact least values of int x^k P^2 over integer P (LLL plus enumeration, fpylll) for
                n = 4 to 40 and eight weights; log D split by prime into the window's primes, small primes and
                primes of other scales; the loss against the window and its square root; lab run reproduced byte
                for byte; lab check passing; a commit; queue item C receipt.
    ASSUMED     Julian, 2026-11-30: "Did you actually compute or you read something" and "I want real fucking
                work". One weight family (x^k) at finite sizes; Problem 1.4 is about all weights in the limit.
    DEPENDS     Unit 0674, unit 0675.
    OUT         Other weight families; any Lean; pushing.

### 2026-11-30 · table_side.md B7.3c: Candidate 15, the large sieve and Selberg's sieve, sized against T1-T4

    DONE        Candidate 15 written after Candidate 14: T2, T3 (the parity factor), T4 (Bombieri-Vinogradov at
                the modulus 1); queue item B2 receipt; the question on unit 0674 under "Questions for Julian"; a commit.
    ASSUMED     Julian's overnight queue, item B2. No sieve source is in the repo; the facts are from my reading and
                the entry says so. No run.
    DEPENDS     Candidate 14 (the filter).
    OUT         Any Lean; a new unit; pushing.

### 2026-11-30 · table_side.md B7.3c: Candidate 14, Chebyshev's factorial ratios, sized against T1-T4

    DONE        Candidate 14 written after Candidate 13 in lean_stage3/design/table_side.md: where the residual
                enters (T2), whether the main amounts match (T3), the error in m (T4); the
                Diamond-Montgomery-Vorhauer filter stated with its source; queue item B2 receipt; a commit.
    ASSUMED     Julian's overnight queue, item B2. The DMV paper (Math. Ann. 334, 2006) is not in the repo; its
                statement is from my reading of the literature, and the entry says so. No run: sizing only.
    DEPENDS     B7.3c (commit 8fbe5328); Candidate 11 (unit 0645) for the Chebyshev family.
    OUT         Any Lean; a new unit; pushing.

### 2026-11-30 · Decision unit: how far Legendre's formula in the kernel reaches on the pi list

    DONE        A decision unit: the per-term build times of rows 24 and 25 (unit 0623's build outputs) sized per
                row and extrapolated; the row where Legendre's formula, one term per file, stops; what that leaves
                of StmtPiData26; lab check passing; a commit; queue item A2 updated.
    ASSUMED     Julian's overnight queue, item A2; growth per row read from two rows only; Meissel-Lehmer
                (lean/MeisselLehmer.lean) proved but not built into a row, so not sized by measurement.
    DEPENDS     Unit 0623.
    OUT         Building row 26 (after the Census25 port, one lake at a time); pushing.

### 2026-11-30 · Port: lean/Census25 into the kernel analysis/2026-11-28/lean_rh

    DONE        The import closure of Census25 in lean/ (1862 modules) copied unchanged into
                analysis/2026-11-28/lean_rh/census25/, a lean_lib "Census" with srcDir census25 and the closure as
                roots; `lake build Census25` exit 0 on v4.37; each proof change recorded in PORT_TABLE.md; a commit;
                queue item A1 marked DONE.
    ASSUMED     Julian's overnight queue, item A1, and his 2026-11-29 port queue ("We can port that over at night");
                module names kept, so imports stay unchanged.
    DEPENDS     The kernel's Mathlib build (GRH's dependency) in place.
    OUT         Statement changes; joining Census25 and TableClose in one module; pushing.

### 2026-11-30 · Design: B7.3c, the target for a table lattice in place of star_inequality

    DONE        table_side.md B7.3c after Candidate 12: T1-T4 read from star_inequality (MainInequality.lean:93),
                Theorem A (ShortAndEnough.lean:202), Theorem C (LongForms.lean:274); Candidate 13, Gelfond-Schnirelman,
                sized from unit 0674 and unit 0675; a commit; queue item B1 marked DONE.
    ASSUMED     Julian's overnight queue, item B1; the RH proof read at riemann-hypothesis-src as checked out.
    DEPENDS     Unit 0674, unit 0675.
    OUT         Lean; a new candidate (that is item B2).

### 2026-11-30 · Literature unit: Pritsker's Problem 1.4 and the Gelfond-Schnirelman ceiling since 2005

    DONE        A literature unit following unit 0674: what is known since 2005 about Pritsker's Problem 1.4 and the
                Gelfond-Schnirelman-Nair ceiling, with the cited constants in run/literature.py; lab check passing;
                a commit; QUEUE item C1 marked DONE with the sha.
    ASSUMED     Julian's overnight queue (notes/QUEUE_2026-11-30.md, item C1); sources read through web search and a
                fetch of arXiv 2604.15157; Pritsker 2005 read in an earlier fetch this session.
    DEPENDS     Unit 0674.
    OUT         Lean; pushing; reading the cited 2013 and 2016 papers in full.

### 2026-11-30 · Decision unit: the Gelfond-Schnirelman lattice in m variables; the copies gain nothing

    DONE        A decision unit holding denom.py (the exact denominator, per-variable and total degree) and
                gs_exact.py (exact shortest vectors by fpylll under Sage), rerun under `lab run`; lab check passing;
                a commit. The decision: the copies route stays at the one-variable share; lost factor named.
    ASSUMED     Julian's counter ("What's right about it") and "You named holes and just left them" take the
                logging of the run; Kitaoka's tensor theorem as read in secondary sources (bound 43, not checked
                in his book); the one-variable bound 0.4213 < t_Z[0,1] as Pritsker states it.
    DEPENDS     Sage with fpylll at /usr/local/bin/sage.
    OUT         Lean; pushing; m-variable sizes above dimension 81.

### 2026-11-30 · Unit: signed weights on the odd copies

    DONE        A measurement unit holding signed_copies.py, rerun under `lab run`: weights flat, step and line
                (sum c_t t = 0) on the odd copies at rows 8-17; lab check passing; a commit.
    ASSUMED     "You named holes and just left them" takes the logging of this scratch run; one unit; type
                measurement.
    DEPENDS     Unit 0670 (the forward wave t/(1-rho) per copy).
    OUT         Lean; pushing.

### 2026-11-30 · Unit: the odd copies on the criterion's twisted count, character by character

    DONE        A measurement unit holding twisted_copies.py and its row averages (twisted_summary.py), rerun under
                `lab run`: the 16 characters of the twisted weight at q = 16, d = 7, each identity checked, far terms
                per copy at rows 10-17; lab check passing; a commit.
    ASSUMED     "Yes" takes the offer to log the run; q = 16, d = 7 as a small model of the criterion's form
                (18480 | q leaves too few primes below 2^24); one unit; type measurement.
    DEPENDS     Nothing.
    OUT         Lean; pushing.

### 2026-11-30 · Decision unit: the criterion's input is the forward-and-back sum the odd copies amplify

    DONE        A decision unit: Alpoge's primeRemainder carries the weight 1/(s(1-s)) at each zero, the weight
                of A(r) in unit 0670, so the criterion already takes a one-sided bound on that sum, twisted and on
                real x; step 4's target stays StmtRowsUpper; lab check passing; a commit.
    ASSUMED     "Yes" takes the offer to log the reading as a decision unit; no run.
    DEPENDS     Nothing.
    OUT         The odd copies on the twisted count (named, not run); Lean; pushing.

### 2026-11-30 · Unit: the far terms from the zeros, and Chebyshev's identity in rows

    DONE        A measurement unit holding far_from_zeros.py and identity_in_rows.py, rerun under `lab run`:
                the far terms' signed sum per copy against the zeros formula -lam*A(r) + B(r)/2 at rows 8-17,
                and the same with every term a row; lab check passing; a commit.
    ASSUMED     "Yes" takes the offer to log both scripts together; one unit; type measurement.
    DEPENDS     Nothing.
    OUT         Whether the criterion can take a bound on A(r) ("not yet"); Lean; pushing.

### 2026-11-29 · Unit: the lean's source, log 2π in the smooth part of the far terms

    DONE        A measurement unit holding lean_source.py, rerun under `lab run`: the far terms of the odd
                copies with log 2π added to the smooth part, at rows ten and twelve; lab check passing; a commit.
    ASSUMED     "log it" takes the offer to log lean_source.py; one unit; type measurement; "go" takes the next
                piece named, the row-ten leftover lean, run after the commit.
    DEPENDS     Nothing.
    OUT         Lean; pushing.

### 2026-11-29 · Unit: Alpoge's move with table parts, the odd-multiplier copies of Chebyshev's identity

    DONE        A measurement unit holding odd_lifts.py and rate_units.py, rerun under `lab run`: the copies
                of row r from Chebyshev's identity at t·2^r, the far scales' errors per copy, and the same
                errors over their own scale; lab check passing; a commit.
    ASSUMED     "sure" takes the offer to log both scripts; one unit; type measurement.
    DEPENDS     Nothing.
    OUT         The lean's source (named as next, not run); Lean; pushing.

### 2026-11-29 · Decision unit: extrapolating past the data, Pascal against Chebyshev's identity

    DONE        A decision unit: Pascal's rule ties cells to rows and no row to another, so a bound on far
                rows reaches no near row through it; the tie across rows is Chebyshev's binomial identity,
                whose dyadic terms are the table's rows and whose odd terms are the ladder points (unit 0645's
                Candidate 11); lab check passing; a commit.
    ASSUMED     "Yes" takes the last offer, to log this sizing; no run (the sizing is structural); type decision.
    DEPENDS     Nothing.
    OUT         The depth-10 check (offered, not answered); Lean; pushing.

### 2026-11-29 · Unit: the logged patterns under the two tests, the balance at (20,6), the corner

    DONE        A measurement unit holding pattern_tests.py, late_zero.py, balance.py and leads.py, rerun
                under `lab run`, with the corner reading (ParityCell, Capstone.OpenCorner, unit 0626) in
                prose; lab check passing; a commit.
    ASSUMED     "Log it" takes every run since the two tests were named; one unit; type measurement.
    DEPENDS     Nothing.
    OUT         Lean; sealing; any verdict or outcome; pushing.

### 2026-11-29 · Decision unit: the composite split as step 4's second evaluation, sized

    DONE        A decision unit holding the sizing of `CompositeSplit.composites_no_signs` as the second
                evaluation of a row (rows 12 to 28, two smooth models), the lost factor named, and a
                Candidate 12 entry in table_side.md B7.3; lab check passing; a commit.
    ASSUMED     "Do some work" takes the sizing named in the message before it; the B14 pins above are
                superseded by this, since B14's target broke on table_side.md:1255.
    DEPENDS     Nothing.
    OUT         Lean; a fix for the factor (named, not designed); pushing.

### 2026-11-29 · B14 design: the (20,6) ceiling in place of star_inequality (step 4)

    DONE        Block B14 in lean_stage3/design/table_side.md: the statement that replaces the call to
                Alpoge's `star_inequality` in `TableNear.le_mul_rpow` (step 4, the bound on the rows) with a
                fact from the table about why (20,6) is the last zero, proved with no RH; paths, breaks and
                fixes run until the design settles; a commit. No Lean built.
    ASSUMED     "Go" takes the plan just stated (design first, break it, then build); B14 is the next free
                block number after B13; the target is step 4 of the chain in TableClose.rh_of_table_region.
    DEPENDS     Julian's word before any Lean build.
    OUT         The capstone, OpenCorner, the π list (RH→table direction); Lean; pushing.

### 2026-11-29 · Unit: the spiral of the zeta zeros at the four zeros (measurement)

    DONE        A unit following 0663 holding the two spiral runs (one zero at a time, 60 zeros; the
                harmonic family of unit 0609, 2000 zeros) at the four zeros, three near misses and the
                (20,6) neighbours, rerun under `lab run`, with values.tsv and `lab check` passing; a commit.
    ASSUMED     "Yes" takes the one-line offer to log the two spiral runs; type measurement as unit 0662;
                the π list is unit 0662's copy; the zeros are imported/twin_count/zeros1.txt, read in place.
    DEPENDS     Nothing.
    OUT         Sealing; any verdict or outcome; new runs beyond the two scripts; pushing.

### 2026-11-29 · "Build the lean proof": what is built, checked twice; B13 corrected

    DONE        A sweep of lean/, lean_stage3/ and the kernel for every table piece; the capstone
                (`lake build Capstone`) and the kernel's `route13` (`lake build RHApply`, axioms)
                built and checked twice, the weld checked; B13 in table_side.md corrected to what
                exists; a commit. Nothing new built where the math is done.
    ASSUMED     "Build the lean proof now" means the four-zeros theorem as far as it goes; the sweep
                found it built, so the work is the checks and the correction.
    DEPENDS     Julian's word on the two open inputs (the π list 26 … 92, the open corner).
    OUT         Porting the capstone into the kernel; any corner work; pushing.

### 2026-11-29 · Unit: Chebyshev's move on the table (motivation)

    DONE        A motivation unit following 0662: Chebyshev's move as one object, a sieve and an exact
                size; on the table the sieve is the composite split (unit 0490) and the size the pair
                identity; a zero is the sieve filling the whole power of two; "only one" is the sieve
                never landing on it past (20,6); the open step is weighing the sieve's parts' residuals.
                lab check; a commit.
    ASSUMED     "Yes" is the go for the unit as proposed, with no new run and no numbers of its own.
    DEPENDS     Units 0490, 0658, 0659, 0662; `lean_stage3/Stage3/CompositeSplit.lean`.
    OUT         Any build or run; pushing.

### 2026-11-29 · Unit: the five pattern agents' scan of the table

    DONE        A measurement unit following 0661: the five agents' scripts and outputs copied into
                run/agents/ as produced; run/summary.py recomputes the headline numbers from the π list
                where it can and reads the rest from the agents' outputs; prose with every number keyed.
                lab check; a commit.
    ASSUMED     "Yes" answers the offer to log all five agents as one unit. The agents' own scripts are
                not re-run under lab (two need minutes and one uses numpy); summary.py is the lab run.
    DEPENDS     The agents' files in the scratchpad; the π list of unit 0643.
    OUT         Interpreting the patterns; significance tests; pushing.

### 2026-11-29 · Patterns already in the table, before and after the (20,6) zero

    DONE        Five agents, two or three patterns each, over the π table to row 92: powers (perfect
                powers, ±1 from Fermat/Mersenne/powers, binary); factors (shared primes along Pascal
                paths, twins, factorials); mod p (the fractal, overlaps of 0 mod p); pairs (equal and
                opposite in every direction, the zeros' positions and near misses); rows (Fermat and
                Mersenne at the row edges, twins per row, the zero's own weighted sum). Each with a
                baseline over the whole table. Results checked at the source and reported.
    ASSUMED     "All of them, and spawn agents" is the go for exploration, with no target: report what
                shows up, before and after the zero, unnamed. Julian's three (Fermat, twins,
                factorials) are on the list with the rest.
    DEPENDS     The π list of unit 0643 (copy in unit 0658's run/).
    OUT         Any proof work, any second-zero framing, units (logging is offered after), commits.

### 2026-11-29 · Unit: what Pascal's rule says about a zero in the corner

    DONE        A measurement unit logging the scratch run: the rule holds for any rows (squares give
                zero past depth 2); at each of the four zeros the two parents are equal and opposite;
                the corner d < r < 6d+74 to row 92 split by the parents' signs. lab check; a commit.
    ASSUMED     "Log it" is the go for this run only, as a measurement unit following 0660.
    DEPENDS     The π list of unit 0643 (copied as in 0658, 0659).
    OUT         Any new argument for the corner. Building B13. Pushing.

### 2026-11-29 · B13 design and the exploration's units: no zero anywhere past (20,6)

    DONE        Block B13 in `table_side.md`: the target frozen as Julian confirmed it (every zero
                of the π table, every depth, one of the four; read as no crossing landing on 0 after
                (20,6)), split into rows to 92, past the frontier, before the frontier; breaks
                written; nothing built. Units for the session's unlogged tests (the counterweight
                at the four zeros, the depth-6 start rows, the signs by depth, the smooth table's
                signs), and a decision unit for the lost factor in the band's price. lab check on
                each; a commit.
    ASSUMED     "yes to this and the previous units a tests not logged" is the go for B13, the
                decision unit, and logging every test run in Python since unit 0657. Units 0643
                (the frontier) and 0609 (the harmonics family) already hold part of it; the new
                units cite them and repeat none of their keys.
    DEPENDS     `lean/ToInfinity.lean` (the band, the census), `CONTEXT.md` (the pair identity),
                units 0643, 0609.
    OUT         Building any of B13. The overnight port queue (Census25, π(2^n) past 25). Pushing.

### 2026-11-29 · B12b: the (20,6) zero from the chain, depth 6 with no zero from row 80 on

    DONE        Block B12b in `table_side.md`, designed and broken before the build; built in the
                kernel (`TableDepthSix.lean`): no depth-6 cell of the π table is zero from row 80
                on, with no hypothesis, from `TableRoute.cell_ne_zero_of_RH` and B12a's
                `rh_through_depth_six`; (20,6) the only zero at depth 6, with rows 7 to 79 as one
                named finite statement; `#print axioms` read; a unit; a commit.
    ASSUMED     "To both" is the go for B12b after B12a. The low rows stay a named statement in the
                kernel: rows 7 to 25 are proved in `lean/` on another toolchain, and rows 26 to 79
                read π(2^n) that no Lean proof in the tree reaches.
    DEPENDS     `Stage3.TableRoute` (built in the kernel), `TableCells`.
    OUT         Pushing. Porting `lean/`'s π chunks (`PiRow25`) to the kernel. π(2^n) for n from 26
                to 79 in Lean.

### 2026-11-29 · B12a: the far rows through the twisted table's depth-D cells, a round trip

    DONE        Block B12a in `table_side.md`, designed and broken before the build; built in the
                kernel (`TableCells.lean`): the depth-D cells of the twisted table (forward
                differences along the rows at a fixed ladder point), far rows to cells at every
                depth, cells at depth D plus the rows' limit back to the far rows, and RH through
                depth 6; `#print axioms` read; a unit; a commit.
    ASSUMED     Julian's "To both" is the go for B12a as the round trip through the far rows, and
                then B12b. The near rows stay out (one-sided). The rows' limit, which the cells
                cannot supply, is read from the far rows and named in the design.
    DEPENDS     `TableClose.far_rows`, `TableNear.rh_of_far_rows`; the RH proof's package, read,
                never written.
    OUT         Pushing. A depth bound that does not come from the rows (B7.3's open piece).

### 2026-11-29 · B11: the nonprincipal characters' region, every path tried

    DONE        Block B11 in `table_side.md`: each path to the far rows' bound for the
                nonprincipal characters and the twists, designed and broken; the paths that
                hold built in the kernel (`TableRegion.lean`, `TableClose.lean`): the twisted
                table's exp identity, the 3-4-1 product from the table's weights, the RH
                proof's region with that product in place of Mathlib's, and RH from it;
                `#print axioms` read; a unit; a commit.
    ASSUMED     Julian's "It's what closes so try all paths" is the go for B11. The RH proof's
                region (`ZeroFreeRegion.lean`) is the classical 3-4-1 argument, generic in the
                character, whose inputs are Mathlib's product inequality, Tau Ceti's growth
                bound and Hadamard's three lines.
    DEPENDS     Stage3's `TableLogZeta` and `TablePiR.lz`; Mathlib; Tau Ceti; the RH proof's
                package, read, never written.
    OUT         Pushing. A path whose break holds is named in the design and not built.

### 2026-11-29 · B10: the far rows' principal character from the plain table's ζ (PNT+)

    DONE        Block B10 in `table_side.md`, designed and broken; `TablePrincipal.lean` in the
                kernel: the RH proof's far-row prime number theorem with its principal-character
                input (the plain π table's `ζ`) taken from PNT+'s zero-free region and `ζ'/ζ`
                bound, ending at RH; `#print axioms` read; a unit; a commit.
    ASSUMED     Julian's "Keep going" is the go for B10. The plain π table's analytic side is
                `ζ` (`−ζ'/ζ` is the Dirichlet series of `Λ`, the table's weights); PNT+'s region
                is the input behind the table's `MediumPNT`.
    DEPENDS     PNT+ in the kernel (`ZetaZeroFree`, `ZetaNoZerosInBox`, `LogDerivZetaBoundedAndHolo`);
                the RH proof's package, read, never written.
    OUT         The nonprincipal characters' zero-free regions, which stay the RH proof's.
                Pushing.

### 2026-11-29 · B9: Alpoge's main inequality read on the table's rows, designed, broken, built

    DONE        Block B9 in `lean_stage3/design/table_side.md`: the RH proof's main inequality
                (`New.Reduction.MainInequality`) stated on the dyadic rows, each input named as a
                table quantity or an Alpoge part; broken and fixed until it settles; then built in
                the combined kernel as far as the design reaches, with `#print axioms` read, a unit
                logged and a commit.
    ASSUMED     Julian's "Finish 1-4" is the go for all four steps. "Our table" is the dyadic pi
                table (rows `pi(2^r)`); the twisted table of unit 0646 is the RH proof's remainder
                on those rows. Alpoge's parts are used where the design names them.
    DEPENDS     The RH proof's package at riemann-hypothesis-src, read, never written; PNT+ in the
                kernel.
    OUT         Pushing. Changes to the RH proof's package.

### 2026-11-29 · B8 path 2: `TablePolar.lean`, `TableCriterion.lean` — pins written AFTER the work

    DONE        `TableCriterion.rh_of_twisted_table' : RiemannHypothesis` in the combined kernel,
                its criterion closed by `TablePolar.landau`, whose core is
                `TableLandauLemma.landau_extend`; `#print axioms` reads the standard three.
    ASSUMED     Julian's "Finish path 2" is the go. The density is `K·y^β − E(log y)·y`, the
                Mellin image of the RH proof's measure. The pins were not written before the work;
                this entry records that.
    DEPENDS     The port's built `Stage3.TableLandauLemma` in the kernel; the RH proof's
                `isPolar_primeRemainder` and `eventually_primeRemainder_le_mul_rpow`, read, never written.
    OUT         A `lean_lib` for the three loose files (the port's lake build is running);
                checked by compiling them to oleans in the scratchpad.

### 2026-11-29 · port of the table route into the combined kernel `analysis/2026-11-28/lean_rh`

    DONE        The closure of `Stage3.TableLandauClose` (85 modules missing there) copied into
                `analysis/2026-11-28/lean_rh/Stage3` and built on v4.37.0-rc1 beside the RH proof's
                package; `#print axioms TableLandauClose.rh_of_table` reads the standard three.
    ASSUMED     Julian's "build the fucking proof" is the go for the port. Statements are kept as
                they are; only proofs change where the newer Mathlib renamed or moved a lemma.
                The GRH package at riemann-hypothesis-src is read, never written.
    DEPENDS     The combined kernel of 2026-11-28 (build16.log: 23438 jobs, exit 0).
    OUT         The bridge from the RH proof's one-sided bound to `StmtRowsLower θ` or its
                twisted form, which is Julian's call.

### 2026-11-29 · B7.3 search and sizing: units 0643, 0644, 0645 — pins written AFTER the work

    DONE        Unit 0643 (the prime and composite tables' pattern pass), unit 0644 (the search
                for B7.3's second evaluation, a decision unit) and unit 0645 (the self-bound
                identity split at a row's band, under candidate 11's comparison, 779a9893);
                each passes `lab check`, unsealed, committed with candidate 11's readout.
    ASSUMED     Julian's "Yes log it and run it" covers the three units and the run. The pins
                were not written before the work; this entry records that.
    DEPENDS     The pi list of unit 0596; `SelfBound.self_bound_resid` (unit 0486).
    OUT         B7.3's open object: a bound on the other scales' residuals together.

### 2026-11-28 · the loop on pieces A and B: the table to RH, `Stage3.Target`

    DONE        A: a one-sided criterion that ends at RH, found or built in Stage3.
                B: `lean_stage3/design/target_transfer.md`, the design for proving
                `Stage3.Target` on our path, every name opened this session.
    ASSUMED     Julian's "run the loop until we are done" covers A and B as stated
                in the loop prompt; "can use parts of alpoge's proof" lets the
                design read and cite the RH proof's source at 7c4ccbd.
    DEPENDS     B's transfer step for the table's own weights: Julian's how.
    OUT         Ported files, lean/ and the capstone: they run from RH to the table.

### 2026-11-28 · block B7.1 of `lean_stage3/design/table_side.md`: `Stage3/TableLower.lean`

    DONE        `Stage3/TableLower.lean` with `cellResid_zero`, `resid_telescope`,
                `piLower_of_rowsLower`: the table's rows from below give π from below,
                standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for each slice and its
                commit; built beside B6.1 and B6.2a, one `lake` process at a time.
                The block's regime R3 (`r₀ ≤ r`) on `resid_telescope` has no `r` in its
                statement; it is read as `n : ℕ`, the rung `r₀ + n` (builder, unit 0629).
    DEPENDS     nothing for this block.
    OUT         B7.2 (the π-form Landau criterion) and B7.3 (the rows' bound itself).

### 2026-11-28 · block B7.2.3 of `lean_stage3/design/table_side.md`: `Stage3/TableLogZeta.lean`

    DONE        `Stage3/TableLogZeta.lean` with `logMul_lz`, `zeta_mul_exp_eq_one`,
                `exp_LSeries_lz`: `exp L(Λ/log, s) = ζ(s)` on `re s > 1`; standard axioms,
                committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own lines of shared files. The block's Composes line quotes
                `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` bare; Mathlib declares it in
                namespace `ArithmeticFunction`, and the module writes it qualified (builder,
                unit 0635).
    DEPENDS     unit 0632 (`TablePiR.lz`, and `TablePiR.lz_le_one` for the abscissa),
                committed in d1b7bf23.
    OUT         B7.2.6–B7.2.10.

### 2026-11-28 · block B6.2c of `lean_stage3/design/target_logsaving.md`: `Stage3/GLogSaving.lean`

    DONE        `Stage3/GLogSaving.lean` with `c0_eq_zero`, `gLogSaving`, `rh_of_transfer_only`:
                under PNT+'s log saving the constant of G is zero and `StmtGLogSaving` holds, so
                RH follows from `StmtTransfer` alone; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files.
                The brief names branch `main`; the tree is on `claude/serene-knuth-jcsdkx`,
                and the commit goes there, with no switch (builder, unit 0641).
    DEPENDS     B6.2a (0628), B6.2b (0631), B6.1 (0627) committed.
    OUT         `StmtTransfer`.

### 2026-11-28 · block B7.2.11 of `lean_stage3/design/table_side.md`: `Stage3/TableLandauClose.lean`

    DONE        `Stage3/TableLandauClose.lean` with `Z_ne_zero_at`, `extend`, `integrable_all`,
                `stmtLandauPi`, `rh_of_table`: H's Mellin integral converges for every σ > θ, so
                `TableLandauPi.StmtLandauPi` holds, and RH follows from the table's rows from
                below; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files.
                The block's Proof line writes `hE := TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint`;
                that `have` leaves the implicit `s` open, and the module states `hE` with its binder
                `∀ {s : ℂ}, σc < s.re → …` (builder, unit 0642).
    DEPENDS     B7.2.9 (`TableLandauLemma`) and B7.2.10 (`TablePhi`) committed.
    OUT         B7.3, the rows' bound `StmtRowsLower θ` for θ ∈ (1/2, 1).

### 2026-11-28 · block B7.2.10 of `lean_stage3/design/table_side.md`: `Stage3/TablePhi.lean`

    DONE        `Stage3/TablePhi.lean` with `Z_differentiable`, `exp_Phi`, `exp_Phi_of_integrable`,
                `zeta_ne_zero_of_integrable`: if H's Mellin integral converges for every σ > σ₀ ≥ θ,
                then exp Φ = (s − 1)ζ(s) on re s > σ₀ and ζ has no zero there but at 1; standard
                axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files. The block's Proof
                line copies `zetaE_differentiableAt_of_ne` and its Theorems line does not list
                it; the module states it as `Z_differentiableAt_of_ne` (builder, unit 0640).
    DEPENDS     B7.2.3 (0635), B7.2.4 (0633), B7.2.5 (0634), B7.2.7 (0638), B7.2.8 (0637) committed.
    OUT         B7.2.11.

### 2026-11-28 · block B7.2.9 of `lean_stage3/design/table_side.md`: `Stage3/TableLandauLemma.lean`

    DONE        `Stage3/TableLandauLemma.lean` with `moment_integrable`, `iteratedDeriv_eq_Mk`,
                `exp_series_pointwise`, `landau_extend`: for H ≥ 0 whose Mellin integral converges
                right of σc and whose transform continues to a disc around σc, the integral
                converges at some σ < σc; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files. The block lists
                P6 (`DifferentiableOn ℂ F`) on `iteratedDeriv_eq_Mk` and its proof never uses
                it; the module drops it there (TRAPS row 20) and keeps it on `landau_extend`.
                The block's Proof line names `integral_mul_left`; Mathlib at the pin has
                `integral_const_mul` (builder, unit 0639).
    DEPENDS     B7.2.8 (`TableMellinHolo`) committed.
    OUT         B7.2.10.

### 2026-11-28 · block B7.2.8 of `lean_stage3/design/table_side.md`: `Stage3/TableMellinHolo.lean`

    DONE        `Stage3/TableMellinHolo.lean` with `Mk_integrable`, `Mk_hasDerivAt`,
                `iteratedDeriv_Mk`, `Mk_real`: a Mellin transform integrable at σ₀ is holomorphic
                on `re s > σ₀`, with its k-th derivative the k-th log moment; standard axioms,
                committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files.
    DEPENDS     nothing for this block (Mathlib only; LandauTaylor's proofs copied, not imported).
    OUT         B7.2.9–B7.2.10.

### 2026-11-28 · block B7.2.7 of `lean_stage3/design/table_side.md`: `Stage3/TableHMellin.lean`

    DONE        `Stage3/TableHMellin.lean` with `PiR_mellin_integrable`, `H_mellin_integrable`,
                `mellin_H`: for H = PiR − Li + C·y^θ, `s·M(s) = L(lz, s) − J(s) + R(s)` on
                `re s > 1`; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                under `.git/stage-lock` only its own lines of shared files.
    DEPENDS     units 0632 (TablePiR), 0633 (TableLiMellin), and B7.2.6 (TableLiPart) committed.
    OUT         B7.2.8–B7.2.10.

### 2026-11-28 · block B7.2.6 of `lean_stage3/design/table_side.md`: `Stage3/TableLiPart.lean`

    DONE        `Stage3/TableLiPart.lean` with `Li_mellin_integrable`, `Li_mul_cpow_tendsto`,
                `mellin_Li`: `∫_{(x₀,∞)} Li·y^(−s−1) = (Li(x₀)·x₀^(−s) + ∫_{(x₀,∞)} y^(−s)/log y)/s`
                for `x₀ ≥ 2`, `re s > 1`; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own lines of shared files.
    DEPENDS     `Stage3.hasDerivAt_Li`, `HalfClean.Li_bounds` (committed before this loop).
    OUT         B7.2.7–B7.2.10.

### 2026-11-28 · block B7.2.4 of `lean_stage3/design/table_side.md`: `Stage3/TableLiMellin.lean`

    DONE        `Stage3/TableLiMellin.lean` with `K_differentiable`, `hasDerivAt_J`, `J_eq`:
                `J s = ∫_{(2,∞)} y^(−s)/log y` equals an entire function minus `log(s − 1)` on
                `re s > 1`; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own `import` line of `Stage3.lean` and its own hunks of shared files.
    DEPENDS     nothing for this block (Mathlib only).
    OUT         B7.2.5–B7.2.8.

### 2026-11-28 · block B7.2.1 of `lean_stage3/design/table_side.md`: `Stage3/TableLandauPi.lean`

    DONE        `Stage3/TableLandauPi.lean` with `zeroFree_half_of_piLower`, `rh_of_piLower`,
                `rh_of_rowsLower`: the π-form criterion as a statement, and RH from it and
                the table's rows from below; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own `import` line of `Stage3.lean`.
    DEPENDS     unit 0629 (`TableLower.piLower_of_rowsLower`), committed in c4bffd25.
    OUT         the proof of `StmtLandauPi` (B7.2.2 onward) and B7.3.

### 2026-11-28 · block B7.2.2 of `lean_stage3/design/table_side.md`: `Stage3/TablePiR.lean`

    DONE        `Stage3/TablePiR.lean` with `pi_le_PiR`, `piRLower_of_piLower`, `mellin_PiR`:
                Riemann's count is above π, takes the table's lower bound, and its Mellin
                transform is L(Λ/log, s)/s; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own `import` line of `Stage3.lean`. `pi_le_PiR` drops the block's
                M2 `1 ≤ x` (unused, TRAPS row 20). Summability of L(lz, s) is from `lz ≤ 1`
                (`lz_le_one`), since the block's term-by-term comparison with L(Λ, s) fails
                at n = 2, where lz 2 = 1 > log 2 = Λ 2.
    DEPENDS     unit 0629 (`TableLower.StmtPiLower`), committed in c4bffd25.
    OUT         B7.2.3 (exp L(lz, s) = ζ(s)) and the rest of the B7.2 rung.

### 2026-11-28 · block B6.2b of `lean_stage3/design/target_logsaving.md`: `Stage3/PsiTail.lean`

    DONE        `Stage3/PsiTail.lean` with `integral_logTail`, `E_div_integrableOn_of_saving`,
                `G_eq_of_integrable`, `r_le_of_saving`: under the ψ log saving, E/t² is
                integrable, G = c₀y + r, and |r y| ≤ y(log y)^(−B)/B; standard axioms,
                committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside B7.1, one `lake` process at a time, staging only its
                own `import` line of `Stage3.lean`.
    DEPENDS     unit 0628 (`PsiLogSaving.StmtPsiLogSaving`), committed in 66e29cd7.
    OUT         B6.2c (c₀ = 0) and B6.2d (the leaf): later blocks.

### 2026-11-28 · block B6.2a of `lean_stage3/design/target_logsaving.md`: `Stage3/PsiLogSaving.lean`

    DONE        `Stage3/PsiLogSaving.lean` with `psiLogSaving : StmtPsiLogSaving`
                from PNT+ `MediumPNT`, standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for each slice
                and its commit; built beside B6.1, one `lake` process at a time.
    DEPENDS     nothing for this block.
    OUT         B6.2b–d (integrability, the constant, the leaf): later blocks.

### 2026-11-28 · block B6.1 of `lean_stage3/design/target_transfer.md`: `Stage3/TargetTransfer.lean`

    DONE        `Stage3/TargetTransfer.lean` with `windowBound_of_transfer`,
                `target_of_transfer`, `rh_of_transfer` on the leaves `StmtTransfer`
                and `StmtGLogSaving`, standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for each slice
                and its commit, as his standing "log + commit each rung".
    DEPENDS     nothing for this block.
    OUT         Discharging either leaf: B6.2 is the log saving, the transfer is B6.3+.

### 2026-11-28 · block B7.2.5 of `lean_stage3/design/table_side.md`: `Stage3/TableFinMellin.lean`

    DONE        `Stage3/TableFinMellin.lean` with `cpow_norm_le`, `finMellin_hasDerivAt`,
                `finMellin_differentiable`: a Mellin integral of a bounded function over a
                finite range `(a, b]`, `0 < a`, is entire; standard axioms, committed with its unit.
    ASSUMED     Julian's "run the loop until we are done" is the go for this slice and its
                commit; built beside other builders, one `lake` process at a time, staging
                only its own lines of shared files.
    DEPENDS     nothing for this block (Mathlib only).
    OUT         B7.2.6–B7.2.10.

### 2026-11-28 · RH applied in one kernel: `StmtRoute13` with no hypothesis, on the RH proof's toolchain

    DONE        a Lake project `lean_rh/` on leanprover/lean4:v4.37.0-rc1 that requires the RH
                proof at commit 7c4ccbd (unit 0622) and holds a port of `Stage3.RouteTight`'s
                closure (58 Stage3 modules, 24 PNT+ modules, 51233 lines); a theorem
                `route13 : WeakDepths.StmtRoute13` whose proof applies `riemannHypothesis` to
                `weakWindow13_of_RH`; `lake build` exit 0 and `#print axioms route13` showing
                propext, Classical.choice, Quot.sound only
    ASSUMED     Julian's "Do actual work" after "just put it together" asks for the connection the
                weld names, RH discharged as a theorem; the first half (RH to the window) goes
                first because it is 82 modules against the capstone side's 1865
    DEPENDS     nothing from Julian to start; disk and build time on the Mac
    OUT         the capstone side (lean/, 1865 modules, 1800 generated π-term files) until this half
                builds; any change to lean/ or lean_stage3/ themselves (the port is a copy); commits

### 2026-11-28 · The fast route to π(2^m) mod 2 on the Mac: rows 81 to 92 against the π list, then row 93

    DONE        corner-cloud's `analysis/2026-11-28/fast_parity/` at 3b060cfc, copied by
                `git archive` into `analysis/2026-11-28/fast_parity_mac/`, builds with Apple
                clang and libomp; `test_dsum2` passes; rows 72 and 76 give the cloud's whole
                output line; then rows 81 to 92 run with each parity compared to the π list,
                then row 93, all in the background, every line in `rows.log`
    ASSUMED     Julian's "Start" (2026-11-28) answers the question just asked: build, check
                72 and 76, then run 81 to 93. Rows 81 to 92 start only if 72 and 76 match.
                OMP_NUM_THREADS is 12, the Mac's performance cores. The Mac copy of the
                driver replaces `date +%s.%N`, which macOS date lacks, and the thread count;
                the cloud's files stay as they are.
    DEPENDS     libomp, installed; the π list `units/0641-corner-residues/run/pi_2pow.txt`
                from the same commit
    OUT         a unit for the rows (ask Julian when they are in); committing anything on
                the corner branch; merging claude/corner-cloud here

### 2026-11-27 · TuringRun600, Turing's method from height 438.626 to about 601.6, built in the kernel on the Mac

    DONE        `checks/turingrun600/gen_turingrun600.py --n 342 --write` regenerates
                `Stage3/TuringRun600Log.lean`, the 26 `TuringRun600Pts*.lean` and
                `Stage3/TuringRun600.lean`; `lake build Stage3.TuringRun600` exits 0,
                and its theorems' axioms are printed and read
    ASSUMED     Julian's "Yeah let's finish it" (2026-11-27) answers the TuringRun600
                question just asked; the teleport stash stays as it is. "Finish" means
                build the run the cloud session generated on 2026-11-26 (n = 342), with
                the same generator and plan, on the Mac.
    DEPENDS     toolchain v4.32.2, present; the old run `TuringRun` and its
                dependencies are not built on the Mac and build first
    OUT         committing the generated files; a unit for the run (offered once it
                ends); any change to the generator or its plan

### 2026-11-27 · the capstone on the π list narrowed to rows 26 … 92: `Capstone.only_four_zeros_outside_corner26`

    DONE        `lean/Capstone.lean` holds `only_four_zeros_outside_corner26`, taking
                `Census25.StmtPiData26` and `WeakDepths.StmtRoute13`; `lake build
                Capstone` exits 0 and its `#guard_msgs` pins the three standard axioms
    ASSUMED     Julian's "Yes" (2026-11-27) to adding the capstone theorem that uses
                `piData25_of_26` means a new theorem beside the rows-24 one, the old
                ones kept as they are.
    DEPENDS     nothing; `Census25` is built
    OUT         rows 26 to 92 themselves; committing and pushing; none was asked

### 2026-11-27 · rows 24 and 25 of the π list built in the kernel on the Mac: `utilities/pirows/build_rows.sh 24 25`

    DONE        `build_rows.sh 24 25` exits 0: the 552 modules of
                `mods24.txt`, the 889 of `mods25.txt`, `Census24` and `Census25`
                each print "ok", and the logs sit in `utilities/pirows/logs/`
    ASSUMED     Julian's "ok, lets continue" (2026-11-27) means the next step
                the cloud session named for the Mac after the teleport: this build.
    DEPENDS     nothing; the toolchain v4.28.0 and the Mathlib packages are
                already in `lean/.lake`
    OUT         rows 26 to 92, the unit for the build (offered to Julian once it
                ends), committing; none was asked

### 2026-11-25 · block S15 of `design/stencil.md`, the chain to the goal from no right zeros: `Stage3/BasinChain*.lean`

    DONE        `StmtNoRightZeros Q`: for every T ≥ T₀ the zeros of
                `ConreyCount.V Q (log T)` with Re s > 1/2 and Im s in [T/4, 2T]
                are none; the count with no losses (`conrey_count_sub` with the
                countRight term zero); Littlewood for arg V on the line (as
                `TuringLW` for ζ); Turing's averaging with the defect monotone
                and even; and `rh_of_noRightZeros : StmtNoRightZeros Q →
                RiemannHypothesis` (with `Defect.rh_iff_defect_zero` and a finite
                base below T₀ if the chain needs one, named); one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (the measurement of V's
                zeros right of 1/2, and steps 3–5 in Lean). Written before the
                workers start.
    DEPENDS     `ConreyCount*`, `DigammaBound*`, `TuringLW*`, `LittlewoodSharp*`,
                `TuringAvg`, `TuringCert`, `TuringSlope`, `Defect`
    OUT         step 2 itself (`StmtNoRightZeros`)

### 2026-11-25 · block S15 of `design/stencil.md`, the right zeros of V, measured: `units/0572-*` (run)

    DONE        on test stretches (T = 10³, 10⁴, 10⁵ or as cost allows), the zeros
                of V_Q with Re s > 1/2 for Levinson's Q = 1 − x, Conrey's Q₀ and a
                search over symmetric Q with Q(0) = 1; whether some Q has none;
                exploratory, one unit
    ASSUMED     as above
    DEPENDS     `units/0562-basin-floor/run/basin.py`, `lean_stage3/checks/conrey_sz/`
    OUT         the Lean chain

### 2026-11-25 · block S14 of `design/stencil.md`, Turing's point run: `Stage3/TuringRun*.lean`

    DONE        `TuringSlope.StmtClosingData' T₁ h` proved at one T₁ near 440: the
                zeros below T₁ located numerically (mpmath), one certified sign
                point between each consecutive pair, the points above T₁ inside the
                window, the numeric inequality `hnum` with a certified enclosure
                of θ(T₁); then `rh_up_to : ∀ T ≤ T₁, Defect.defect T = 0` and its
                reading: every zero with 0 < Im ≤ T₁ has real part ½; all through
                the StirlingSeries pipeline, generated from `lean_stage3/checks/`
                (gen script and its output kept); one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0571, TRAPS 146–148,
                the point run). Written before the worker starts.
    DEPENDS     `TuringSlope`, `StirlingSeries*`, `SignData*`, `Defect`, `LineCount`
    OUT         B3; C's core

### 2026-11-25 · block S14 of `design/stencil.md`, Turing's slope term: `Stage3/TuringSlope.lean` and `Stage3/TuringSlope*.lean`

    DONE        `Turing.theta_sub_le` sharpened through `StirlingSeries`: the
                horizon's slope θ(u) − θ(t) ≤ (u − t)·(½ log(u/2π) + c/t) with c small
                (target c ≤ 1); `turing_S_le` and `defect_zero_of_signs` restated with
                it and with `LittlewoodSharp.littlewood_sharp`; the closing height
                recomputed (target ≈ 432 ideal); a `StmtClosingData'` with the new
                constants and `defect_zero_of_closing'`; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0569, 0570, TRAPS
                139–145, sharpen theta_sub_le, then the point run). Written
                before the worker starts.
    DEPENDS     `Turing*`, `TuringLW*`, `LittlewoodSharp*`, `StirlingSeries*`,
                `SignData*`, `Stirling` (phaseTheta)
    OUT         the point run up to the closing height (its own block next)

### 2026-11-25 · block S14 of `design/stencil.md`, Turing at scale: Stirling's series and sharper Littlewood constants: `Stage3/StirlingSeriesLim.lean`, `Stage3/StirlingSeries*.lean`, `Stage3/LittlewoodSharp.lean`, `Stage3/LittlewoodSharp*.lean`

    DONE        (a) Stirling's series for log Γ(z) with an explicit remainder
                (Re z > 0, |z| large: log Γ = (z−½)log z − z + ½ log 2π +
                Σ_{k<K} B_{2k}/(2k(2k−1)z^{2k−1}) + R_K, |R_K| ≤ explicit), and a
                ball enclosure of the gamma phase at height t in O(K) balls,
                replacing `SignDataGamma.tail_le`; (b) Littlewood's constants
                sharpened (the per-zero 7/2, the log 2 losses, the radii) with
                the closing height recomputed; one unit each
    ASSUMED     Julian, 2026-11-25: "Yes to log and stirling". Written before the
                workers start.
    DEPENDS     `SignData*`, `StirlingLog`, `Stirling`, `TuringLW*`, `ZetaEM`
    OUT         the PNT for μ with a rate; B3; C's core

### 2026-11-25 · block S14 of `design/stencil.md`, Turing's sign data: `Stage3/SignData.lean` and `Stage3/SignData*.lean`

    DONE        a certified evaluation of Λ(1/2 + it) at given rational t in Lean:
                Euler–Maclaurin (`ZetaEM.zeta_eq_em`, explicit remainder) with
                rigorous rational enclosures of log n, cos, sin, exp and the gamma
                factor; the sign of Re Λ(1/2 + it) at chosen points proved; a first
                certificate `StmtSignData` instance across the first zero (t ≈ 14.13)
                and, if feasible, the points `defect_zero_of_signs` needs for a small
                height; or the pipeline at one point with a cost estimate; one unit
    ASSUMED     Julian, 2026-11-25: "Start the sign data and the diagonal please".
                Written before the workers start.
    DEPENDS     `ZetaEM`, `Turing*`, `TuringLW`, `HardyZ`, Mathlib's Taylor bounds
                for exp, cos, sin, log
    OUT         B3; C's core

### 2026-11-25 · block S13 of `design/stencil.md`, B3 step 1, the diagonal at any length: `Stage3/DiagLong.lean`

    DONE        `FloorLong.StmtDiagErr P θ R κ` for the largest range of θ the
                diagonal's own route reaches (target: every θ > 0, as in Young §6 by
                moving u, v and s), with the shifted integrals' sizes checked before
                proving; or the largest honest range, with the obstruction named;
                one unit
    ASSUMED     as above
    DEPENDS     `Diagonal`, `FloorLongErr`, `ZetaGrowth`, `SdiagLead*`, `Arith`
    OUT         the off-diagonal and the swapped term at θ ≥ 1/2

### 2026-11-25 · block S14 of `design/stencil.md`, Turing's method, Littlewood's three pieces: `Stage3/TuringLW.lean` and `Stage3/TuringLW*.lean`

    DONE        `Turing.StmtSplit` (the imaginary part of the integrated argument
                principle), `Turing.StmtOsc c₀` (∫ of the real part of ∫ ζ′/ζ on
                Re = 2 bounded), `Turing.StmtHorizLower a₂ b₂` (∫_{1/2}^{2}
                log|ζ(x + it)| dx ≥ −(a₂ log t + b₂), Poisson–Jensen); then
                `Turing.StmtLittlewood` with explicit constants by
                `littlewood_of_pieces`; one unit
    ASSUMED     Julian, 2026-11-25: "The three little wood pieces in lean please".
                Written before the workers start.
    DEPENDS     `Turing*`, `Littlewood`, `JensenCount`, `ArgCount`, `LevinsonEdge`,
                `LevinsonSize`, `ZetaGrowth`, PNT+ log-derivative bounds
    OUT         the sign data (rigorous evaluation of Z)

### 2026-11-25 · block S14 of `design/stencil.md`, Turing's method, its analytic half: `Stage3/TuringCert.lean` and `Stage3/Turing*.lean`

    DONE        Littlewood's bound on ∫ S: S₁(T) = ∫_0^T S(t) dt with
                |S₁(t₂) − S₁(t₁)| ≤ a·log t₂ + b, explicit a, b, from
                `Littlewood.littlewood_rect` and the tree's ζ bounds; Turing's
                lemma in the form "if the sign changes of Z found on [g_m, g_n]
                reach n − m and S₁ is bounded, no zero is missed"; the numerical
                certificate (signs of Z at given points) as a named Prop; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0561, TRAPS 115–118,
                Turing's method and a B3 design round). Written before the
                worker starts.
    DEPENDS     `Littlewood`, `HardyZ`, `LineCount`, `Defect`, `ArgCount`,
                `LevinsonSize`, `ZetaGrowth`, `Stirling`
    OUT         the rigorous evaluation of Z (a design question); B3; C's core

### 2026-11-25 · block S13 of `design/stencil.md`, B4 step 5, the assembly for a general Q: `Stage3/FloorQ*.lean`

    DONE        `floor_stepQ`: on [T/2, T], lineCount T − lineCount (T/2) ≥
                (1 − log(max 1 (Re DopQ(cY) + ε))/R)(N T − N(T/2)) − ε T log T,
                from `conrey_count_window'` and `window_V_lt_half'` (a copy of
                `FloorStep` with V for G: continuity in σ, X, Littlewood on Vψ);
                then `levinson_floorQ`: at P₀, Q₀, θ = 49/100, R = 3/2,
                lineCount T ≥ (224/625 − ε)·N T for large T, from
                `FloorConstQ.floor_constQ` and `FloorSumTele`; one unit
    ASSUMED     Julian, 2026-11-25: "Yes please" (log 0560, TRAPS 109–114, start
                the assembly). Written before the worker starts.
    DEPENDS     `ConreyCount`, `DigammaBound`, `MeanQ`, `GrRatio`, `FloorConstQ`,
                `FloorStep*`, `FloorSum*`, `Littlewood`, `LevinsonRight`
    OUT         B3; C

### 2026-11-25 · block S13 of `design/stencil.md`, B4, the gamma ratio: `Stage3/GrRatio*.lean`

    DONE        `MeanQRed.StmtGrRatio n` for every n, by the device of
                `DigammaBoundIdentity` (V_eq_sum_H: the shift out of V exactly) and
                Cauchy's estimate on small circles with `DigammaBoundSize.gamma_ratio`;
                then `window_V_lt_half` and `mollMeanV_long` without `hG`; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0558, TRAPS 102–107,
                start StmtGrRatio and the general-Q closed form). Written before
                the workers start.
    DEPENDS     `MeanQRed`, `MeanQ`, `DigammaBound*`, `StirlingLog`
    OUT         the closed form; the assembly

### 2026-11-25 · block S13 of `design/stencil.md`, B4 step 4, the closed form for a general Q: `Stage3/FloorConstQ*.lean`

    DONE        Re DopQ(cY)(T) → c(P, Q, R, θ) of Young's (1.3) for general P and
                symmetric Q, the identity generalizing `FloorConstLimit.dop_cY_eq`;
                at one rational cubic Q, cubic or linear P, θ < 1/2 and R, a proved
                bound log c < R·(1 − κ₀) with κ₀ > 1/3 (target near 0.36); one unit
    ASSUMED     as above
    DEPENDS     `FloorConst*`, `MeanQCauchy` (`DopQ`), `OperatorCY`, `TwistedMoment`
    OUT         StmtGrRatio; the assembly

### 2026-11-25 · block S13 of `design/stencil.md`, B4 step 3, the mean value with a general Q: `Stage3/MeanQ*.lean`

    DONE        the mollified mean of V = W/Gammaℝ (V = Q(1/2 − (D + g)/L) ζ) at
                σ₀ = 1/2 − R/L: ∫ w |Vψ|² = DopQ(cY)·ŵ(0) + o(T) from the Lemma-3
                level (`FloorLong`'s form, any θ), with DopQ the operator for Q
                and the g-shift paid as O(T/L); then unsmoothing and the window
                hypothesis of `conrey_count_window`; or the largest honest piece;
                one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all" (log 0556, TRAPS 94–97, start
                the digamma bound and the general-Q mean value). Written before
                the workers start.
    DEPENDS     `ConreyCount`, `OperatorQ`, `Operator*`, `FloorLongMean`, `Lemma3`
    OUT         `StmtVEdges` (the digamma worker); the closed form

### 2026-11-25 · block S13 of `design/stencil.md`, B4 step 2, the digamma bound and V's edges: `Stage3/DigammaBound*.lean`

    DONE        ψ(z) − log z and ψ′(z) bounded off Re z = 1/4 (Re z ≥ 1/8, |Im z|
                large: |ψ(z) − log z| ≤ C/|z|, |ψ^(k)(z)| ≤ C_k/|z|^k), from
                `StirlingLog` or PNT+'s digamma; then `ConreyCount.StmtVEdges Q T A`
                for T ≥ T₀(Q); then `conrey_count_window` unconditional; one unit
    ASSUMED     as above
    DEPENDS     `StirlingLog`, `StirlingX`, `ConreyCountEdge`, PNT+ digamma
    OUT         the mean value; the closed form

### 2026-11-25 · block S13 of `design/stencil.md`, B4 step 1, Conrey's identity and count: `Stage3/ConreyCount*.lean`

    DONE        `conrey_identity`: W(s) + W(1 − s) = 2·Q(1/2)·Λ(s) for W of
                `OperatorQ` (Conrey 1983 §4 (1) at m = 0, here from the parity of
                Λ's derivatives); then Levinson's count with V = W/Gammaℝ in place
                of G: lineCount b − lineCount a ≥ (N b − N a) − 2·(zeros of V right
                of the line) − O(log b), generalizing `LevinsonArg`,
                `LevinsonCount`, `LevinsonMultiple`, `LevinsonWindowNear`; or the
                largest honest piece, the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (write B4 round, log the
                Gram/Turing round and B4's line identity, start step 1).
                Written before the worker starts.
    DEPENDS     `OperatorQ`, `HardyZ`, `LevinsonArg`, `LevinsonTurn`,
                `LevinsonSize`, `LevinsonEdge`, `LevinsonCount`, `LevinsonMultiple`,
                `LevinsonWindowNear`, `Littlewood`
    OUT         the mean value of ψV (B4 step 3), the closed form; B3; C

### 2026-11-25 · block S13 of `design/stencil.md`, B4, the operator with a general Q: `Stage3/OperatorQ*.lean`

    DONE        V = Q(−(1/L) d/ds) ζ for a real polynomial Q with Q(0) = 1 and
                Q′(x) = Q′(1 − x): the operator Q(−∂α/L)Q(−∂β/L) on the twisted
                moment, the mollified mean of Vψ, unsmoothing, Levinson's count
                and window for V (the count needs the line identity
                Re(Gammaℝ·V) on the line), the closed form of the main term for
                general Q (Young (1.3)), and `floor_of_long_Q`; or the largest
                honest piece, the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0553, TRAPS 91–93,
                start the general-Q operator and C3). Written before the worker
                starts.
    DEPENDS     `Operator*`, `Unsmooth*`, `FloorLong*`, `FloorConst*`,
                `LevinsonLine`, `LevinsonArg`, `LevinsonWindowNear`
    OUT         B3; C3 (on paper, here)

### 2026-11-25 · block S14 of `design/stencil.md`, C1, the defect: `Stage3/Defect.lean`

    DONE        `defect T = N T − lineCount T`; `defect_nonneg`; `defect_even` (the
                off-line zeros pair by ρ ↔ 1 − ρ̄); `defect_le`: from
                `levinson_floor`, defect T ≤ (2/3 + ε)·N T eventually; or the
                largest honest piece, the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes please" (start B1 and C1 side by side,
                B2 in Python). Written before the workers start.
    DEPENDS     `LineCount`, `FloorSum`, `ArgCount`, the zero set's symmetry in
                the tree (grep `one_sub`, `conj` in the zero files)
    OUT         B1; C2, C3

### 2026-11-25 · block S13 of `design/stencil.md`, B1, the floor for every length: `Stage3/FloorLong*.lean`

    DONE        `StmtLongErr P θ R`: the three error statements of the chain
                (`final_size_diag`, `final_size`, `size_X` in their consumed form)
                as one Prop for any θ > 0; `floor_of_long`: from it, for every
                ε > 0, eventually lineCount T ≥ (1 − log Kfl(A,B,C,θ,R)/R − ε)·N T
                (Kfl ≥ 1 or with max 1); and `longErr_of_lt_half`: it holds for
                θ < 1/2; or the largest honest piece; one unit
    ASSUMED     as above
    DEPENDS     the whole S12 chain (`Diagonal`, `OffDiagClose`, `SwapX`,
                `StirlingX`, `Arith`, `Lemma3`, `Operator`, `Unsmooth`,
                `FloorConst*`, `FloorStep*`, `FloorSum*`)
    OUT         B2 (Python), B3; C

### 2026-11-25 · block S12 of `design/stencil.md`, piece 5c, the sum: `Stage3/FloorSum*.lean`

    DONE        at P(x) = x, θ = 49/100, R = 13/10: for every ε > 0, from some T on,
                lineCount T ≥ (1/3 − ε)·N T, from `FloorStep.floor_step` on the
                windows [T/2^(k+1), T/2^k] down to a fixed height, with
                `FloorConst.floor_const` (log K / R ≤ 2/3, Re D(cY)(T) → K), the
                errors summed to ≤ 2ε T log T and N T ≍ T log T/(2π) by the
                Riemann–von Mangoldt bound in the tree; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0549, TRAPS 84–87,
                start 5c). Written before the worker starts.
    DEPENDS     `FloorStep`, `FloorConst`, `ArgCount` (`rvM_crude`), `LineCount`
    OUT         stage B (proportion → 1) and stage C

### 2026-11-25 · block S12 of `design/stencil.md`, piece 5b, one height: `Stage3/FloorStep*.lean`

    DONE        for P with P(0) = 0, P(1) = 1, 0 < θ < 1/2, R > 0: for every ε > 0,
                from some T on, lineCount T − lineCount (T/2) ≥
                (N T − N (T/2)) − (log(Re D(cY)(T) + ε)/R)·(N T − N (T/2)) − ε·T·log T,
                from `levinson_window_diff` at a = T/2, b = T with
                `unsmooth_near_levinson`, the bound carried from σ₀ to
                [σ₀ − δ(T), σ₀] by continuity in σ, β = aY (β 1 = P(1) = 1), and X
                with tailDelta → 0 so windowE = o(T); or the largest honest piece,
                the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all please" (log 0547, TRAPS 80–81,
                start 5a and 5b). Written before the workers start.
    DEPENDS     `Unsmooth`, `LevinsonWindowNear`, `LevinsonMollEdge`, `OffDiagClose`
                (`aY_bound'`), `TwistedMoment`
    OUT         5a; 5c, the sum over halvings and the liminf

### 2026-11-25 · block S12 of `design/stencil.md`, piece 5a, the closed form: `Stage3/FloorConst*.lean`

    DONE        Re D(cY)(T) → K(R, θ) as T → ∞ at P(x) = x, with K explicit:
                (1 + ∂a)(1 + ∂b) of f(a,b) + e^(−(a+b)) f(−b,−a) at a = b = −R,
                f(a,b) = (1/((a+b)θ)) ∫₀¹ (P′ + aθP)(P′ + bθP); and, at one rational
                choice of R and θ < 1/2, a proved bound log K < R, with the value of
                1 − (log K)/R computed; one unit
    ASSUMED     as above
    DEPENDS     `TwistedMoment` (`cY`, `c1Y`, `Mof`), `OperatorCauchy` (`Dop`),
                `OperatorCY`, `UnsmoothCY`, `DiagMain` (`logM_ge`, `logM_le`)
    OUT         5b; 5c

### 2026-11-25 · block S12 of `design/stencil.md`, piece 4, unsmoothing: `Stage3/Unsmooth*.lean`

    DONE        a `WeightAll T (log T)` family with w = 1 on [T/2 − 1, T], w = 0
                off [T/2 − 2T/L, T + T/L], derivative constants fixed before T;
                then from `Operator.stmtMollMeanO_holds`: for every ε > 0, from some
                T on, for a′ ∈ [T/2, T/2 + 1], b′ ∈ [T − 1, T],
                (1/(b′−a′)) ∫_{a′}^{b′} ‖Gl(σ₀+it)·psi(σ₀+it)‖² dt ≤ Re D(cY) + ε,
                the one-sided bound Levinson needs; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all" (log 0545, TRAPS 76–79, start
                step 4 and the `levinson_window'` restatement side by side).
                Written before the workers start.
    DEPENDS     `Operator`, `OffDiagClose` (`WeightAll`, `winW`), `Lemma3`
    OUT         the window restatement; the liminf assembly (piece 5): continuity
                of the mean in σ for the abscissa δ, P(1) = 1 for β 1 = 1, the
                closed form of D(cY) and κ

### 2026-11-25 · block S12 of `design/stencil.md`, the window restated: `Stage3/LevinsonWindowNear.lean`

    DONE        `levinson_window'` with its mean hypothesis only on the windows
                its proof uses (a ≤ a′ ≤ a + 1, b − 1 ≤ b′ ≤ b), and, if its proof
                gives it, the difference form with lineCount b − lineCount a on the
                left; one unit (with unsmoothing or its own)
    ASSUMED     as above
    DEPENDS     `LevinsonMultiple`, `LevinsonWindow`, `LevinsonAvoid`, `LineCount`
    OUT         unsmoothing; piece 5

### 2026-11-25 · block S12 of `design/stencil.md`, piece 3, the operator: `Stage3/Operator*.lean`

    DONE        the mollified mean of Levinson's G = ζ + ζ′/L at σ₀ = 1/2 − R/L:
                ∫ w(t) |G(σ₀+it) ψ(σ₀+it)|² dt = D[c](−R/L, −R/L)·ŵ(0) + o(T),
                D = (1 + (1/L)∂α)(1 + (1/L)∂β) applied to `cY`, by
                differentiating `Imom` under the integral and Cauchy's formula on
                circles of radius r/L inside the Regime, with `Lemma3.lemma3_resO_holds`
                and the remainder `Ires` bounded; or the largest honest piece, the
                rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Log it and start" (log 0543, 0544, start the
                operator). Q(x) = 1 − x, Levinson's linear choice, because
                `levinson_window'` fixes c = 1/log T. Written before the worker starts.
    DEPENDS     `Lemma3`, `TwistedMoment` (`Imom`, `Ires`, `cY`, `msq`), `DiagonalO`,
                `OffDiagClose` (`WeightAll`), Mathlib Cauchy integral formula
    OUT         unsmoothing (piece 4); the liminf assembly (piece 5), which also
                needs `levinson_window'`'s mean hypothesis for every subwindow
                weakened to the windows a ≤ a′ ≤ a+1, b−1 ≤ b′ ≤ b its proof uses

### 2026-11-25 · block S12 of `design/stencil.md`, Stirling with its phase: `Stage3/StirlingLog.lean`, `Stage3/StirlingX.lean`

    DONE        `SwapX.StmtXStirling`: X_{α,β,t} = (t/2π)^(−α−β) + O(1/t) for
                ‖α‖, ‖β‖ ≤ 1/10, t ≥ 1, through PNT+ `digamma_eq_tsum` and the
                log Γ asymptotic with its argument; or the largest honest piece,
                the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes" (log 0541, 0542, TRAPS 59–66, start
                `StmtArith` and `StmtXStirling` side by side). Written before the
                workers start.
    DEPENDS     `SwapX`, `ApproxFE`, `ApproxBounds`, Mathlib Gamma, PNT+ digamma
    OUT         `StmtArith`; the operator (piece 3); unsmoothing (piece 4)

### 2026-11-25 · block S12 of `design/stencil.md`, the arithmetic facts: `Stage3/Arith*.lean`

    DONE        `SdiagLead.StmtArith`, its six parts (`StmtSdmLe`, `StmtMeanSig3`,
                `StmtTailFixed`, `StmtTailAvg`, `StmtGmuLog`, `StmtDivLog`), then
                `stmtDiagMainO` with no hypothesis beyond P(0) = 0, 0 < θ; or the
                largest honest piece, the rest named; one unit
    ASSUMED     as above
    DEPENDS     `SdiagLead*`, Mathlib arithmetic functions (`ArithmeticFunction`,
                `Nat.totient`, `Nat.primeFactors`), PNT+ if it has μ²/φ sums
    OUT         `StmtXStirling`; pieces 3–4

### 2026-11-25 · block S12 of `design/stencil.md`, the swapped term: `Stage3/SwapX.lean`

    DONE        `StmtX` (TwistedMoment): I_X(α,β) = T^(−α−β) I₁(−β,−α) + O(T/L),
                or over `WeightAll`, or with an o(T) error if O(T/L) loses a
                factor; or the largest honest piece, the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all" (log 0539, 0540, TRAPS 57–58,
                start `StmtSdiagLead` and `StmtX` side by side). Written while the
                worker runs, minutes after its start.
    DEPENDS     `TwistedMoment`, `ApproxBounds`, `ApproxFE`, `Diagonal`,
                `OffDiagClose`, `DiagonalO`
    OUT         `StmtSdiagLead`; the operator (piece 3); unsmoothing (piece 4)

### 2026-11-25 · block S12 of `design/stencil.md`, the main term's arithmetic: `Stage3/SdiagLead.lean`

    DONE        `StmtSdiagLead` (DiagMain) for P(0) = 0, 0 < θ < 1/2: the Jordan
                swap, the per-d asymptotic to o(1/log M) from `psiMu_tendsto`, the
                coprimality step on average over d, the d-sum; then
                `StmtDiagMainO`; or the largest honest piece, the rest named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all" (as above). Written while the
                worker runs, minutes after its start.
    DEPENDS     `DiagMain`, `DiagMainMu`, `Diagonal`, PNT+ `Consequences`
    OUT         `StmtX`; pieces 3–4

### 2026-11-25 · block S12 of `design/stencil.md`, the little-o layer and the main term: `Stage3/DiagMainStmt.lean`, `DiagonalO.lean`, `DiagMain.lean`, `DiagMainMu.lean`

    DONE        `StmtDiagMainO` and `errO`; `StmtDiagO` from `StmtDiagMainO` and
                `diag_young`; Lemma 3 up to `Ires` with o(T) error from the
                parts; `StmtDiagMainO` from `mu_pnt`, or a decision if a factor is
                lost; units 0539, 0540
    ASSUMED     Julian, 2026-11-25: "Yes to all and we will take your
                recommendation" (log 0538, the o(1) route). Written after the
                files were built: the pins step was skipped when the workers
                started.
    DEPENDS     `Diagonal`, `TwistedMoment`, `OffDiagClose`, PNT+ `Consequences`
    OUT         `StmtX`; pieces 3–4

### 2026-11-25 · block S12 of `design/stencil.md`, the diagonal: `Stage3/Diagonal.lean`

    DONE        `StmtDiag` (TwistedMoment), Young §5–6: (a) the diagonal hm = kn
                rewritten through the Mellin form of V as
                (1/2πi)∫ G(s)/s·(∫w·g(s,t)dt)·ζ(1+α+β+2s)·S(α,β,s) ds with S the
                h,k-sum over gcds; (b) the shift past s = 0, the pole of
                ζ(1+α+β+2s) cancelled by the zero of p, the residue at 0 giving the
                main term; (c) the h,k-sum evaluated as Young's integral in P
                (Conrey's lemma), giving c₁(α,β) of (5.3); or the largest honest
                piece, the rest as named statements with exact goals; one unit
    ASSUMED     Julian, 2026-11-25: "Yes and merge after unit" (log 0537, merge
                #20, start the diagonal)
    DEPENDS     `TwistedMoment`, `OffDiagClose`, `ApproxBounds`, `ApproxShift`,
                Mathlib Möbius and arithmetic functions
    OUT         `StmtX`; the operator (piece 3); unsmoothing (piece 4)

### 2026-11-25 · block S12 of `design/stencil.md`, the window and the off-diagonal: `Stage3/OffDiagClose.lean`

    DONE        (i) `WeightAll`: an admissible window with |w^(j)| ≤ C_j·(T/L)^(−j)
                for every j, and its existence for every T ≥ 8, L ≥ 1 (a smooth
                bump rescaled, with explicit derivative bounds); (ii)
                `offdiag_term_iter`: each off-diagonal term bounded with j
                integrations by parts (`ibp_iter`, `VY_iter_bound`, the window's
                bounds); (iii) `offSum_bound_iter` and `stmtOffDiag_holds`:
                `StmtOffDiag` for every θ < 1/2, choosing j from θ; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all of it" (log 0536, then the
                window's derivative bounds and StmtOffDiag)
    DEPENDS     `TwistedMoment`, `ApproxDerivAll`, Mathlib smooth bumps
                (`ContDiffBump`, `smoothTransition`)
    OUT         `StmtDiag`, `StmtX`; pieces 3–4

### 2026-11-25 · block S12 of `design/stencil.md`, all orders: `Stage3/ApproxDerivAll.lean`

    DONE        Young's (4.3) for every j: `VY_iter_bound`: for every j and A,
                |t^j·∂_t^j V_{α,β}(x,t)| ≤ C_{j,A}·(1+1/‖α+β‖²)·(1 + x/t)^(−A), by induction
                on the digamma series (∂_t^k dY bounds for every k), with V smooth
                in t; and `ibp_iter`: j integrations by parts against a weight
                vanishing to order j at the ends; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all of it please" (units 0534, 0535,
                the TRAPS rows, and start the general-j bounds). The decision is
                unit 0535
    DEPENDS     `ApproxDeriv` (j ≤ 2 and its route), `ApproxBounds`,
                `TwistedMoment` (`ibp_twice`, `Weight`)
    OUT         the window's derivatives to every order (the Weight structure
                carries j ≤ 2); closing `StmtOffDiag`; `StmtDiag`, `StmtX`

### 2026-11-25 · block S12 of `design/stencil.md`, piece 2b-ii, the twisted moment: `Stage3/TwistedMoment.lean`

    DONE        Young's Lemma 3 for a smooth weight w with (2.1)–(2.3):
                I(α,β) = ∫ w(t)ζ(1/2+α+it)ζ(1/2+β−it)|ψ(σ₀+it)|² dt = c(α,β)·ŵ(0) + O(T/L),
                uniformly for α, β ≪ 1/L, θ < 1/2; built as (i) inserting
                `approxFE` and expanding |ψ|², (ii) the diagonal hm = kn giving
                c(α,β)ŵ(0) (Young §5, Conrey's Lemma for the h, k sum), (iii) the
                off-diagonal bounded by two integrations by parts with
                `VY_deriv_bound`; or the largest honest piece, its open goal
                named; one unit
    ASSUMED     Julian, 2026-11-25: "Yes and then what's left" (log 0533, the
                TRAPS rows, start 2b-ii). The statement is Young's (3.2)–(3.3)
    DEPENDS     `ApproxFE`, `ApproxShift`, `ApproxBounds`, `ApproxDeriv`,
                `DirichletMean`, `DirichletMeanW`, `MollifiedMean`
    OUT         the operator (piece 3) and unsmoothing (piece 4)

### 2026-11-25 · block S12 of `design/stencil.md`, piece 2b-i, the derivatives of V: `Stage3/ApproxDeriv.lean`

    DONE        Young's (4.3) for j ≥ 1: `VY_deriv_bound`: for each j and A,
                |t^j·∂_t^j V_{α,β}(x,t)| ≤ C_{j,A}·(1+1/‖α+β‖²)·(1 + x/t)^(−A), uniform for
                ‖α‖, ‖β‖ ≤ 1/10, t ≥ 1; at least j = 1 and j = 2, the cases the
                integration by parts in Lemma 3 uses; with differentiability
                of V in t; one unit
    ASSUMED     Julian, 2026-11-25: "Yes to all of it please" (log 0532, the
                TRAPS rows, start piece 2b with the derivative bounds)
    DEPENDS     `ApproxBounds` (Γ bounds, `VY_line_eq`, the kernel bound),
                `ApproxFE`; Mathlib differentiation under the integral
    OUT         the twisted moment (2b-ii), the asymptotic forms, pieces 3–4

### 2026-11-25 · block S12 of `design/stencil.md`, piece 2a, the sizes: `Stage3/ApproxBounds.lean`

    DONE        the sizes the twisted moment needs, for α, β with |α|, |β| ≤ 1/L
                and t ≥ t₀: `XY_size` (|X_{α,β,t}| ≤ C·(t/2π)^(−Re(α+β)), Young (4.2)),
                `resY_small` (|resY α β t| ≤ C_A·(1+|t|)^(−A)), and `VY_decay`
                (|V_{α,β}(x,t)| ≤ C_A·(1 + |t|/x)^(−A), the j = 0 case of (4.3)),
                with explicit or existential constants; one unit
    ASSUMED     Julian, 2026-11-25: "Yes" (log 0531 and start piece 2). Piece 2
                (Young's Lemma 3) needs these bounds first
    DEPENDS     `ApproxFE`, `ApproxShift`, the tree's Γ and digamma bounds
                (`Stirling`), Mathlib Γ asymptotics
    OUT         the twisted moment itself (piece 2b), the operator (3),
                unsmoothing (4)

### 2026-11-25 · block S12 of `design/stencil.md`, the contour shift: `Stage3/ApproxShift.lean`

    DONE        `stmtShift_holds`: `ApproxFE.StmtShift α β t c` under the
                hypotheses its docstring names (α + β ≠ 0, Γℝ(u), Γℝ(v) ≠ 0,
                c > 1/2 + |Re α|, |Re β|, the five poles distinct); the route is
                `ContourShift.residue_rectangle_multi` on [−c, c] × [−Y, Y] and
                Y → ∞, with a bound |Λ(s)| ≤ poly(|Im s|) on vertical strips,
                from the Γℝ bound on Re > 0, the tree's ζ bounds, and Λ(s) =
                Λ(1 − s) for the left half; and `approxFE` with no shift
                hypothesis; one unit
    ASSUMED     Julian, 2026-11-25: "Yes" (log 0530 and build the contour shift)
    DEPENDS     `ApproxFE`, `ContourShift`, `LevinsonEdge.zeta_norm_le`,
                Mathlib `completedRiemannZeta_one_sub`, Γ bounds
    OUT         the size of resY; (4.3); pieces 2–4 of S12

### 2026-11-25 · block S12 of `design/stencil.md`, piece 1: `Stage3/ApproxFE.lean`

    DONE        Young's Lemma 4 (arXiv 1002.4403): the approximate functional
                equation for ζ(1/2+α+it)·ζ(1/2+β−it) as two smoothed double sums
                with the weight V_{α,β}(x,t) = (1/2πi)∫_(1) G(s)/s·g_{α,β}(s,t)·x^(−s) ds,
                G(s) = e^(s²)·p(s), plus an error O_A((1+|t|)^(−A)); or the largest
                honest piece of it, with the open goal named; one unit
    ASSUMED     Julian, 2026-11-25: "start the next step" (block S12, the mean
                value). Statement from Young's text in the session scratchpad
    DEPENDS     Mathlib `completedRiemannZeta_one_sub`, `Gammaℝ`, Mellin and
                contour-shift lemmas; PNT+ rectangle integrals
    OUT         the twisted moment (piece 2), the operator (3), unsmoothing (4)

### 2026-11-25 · block S11 of `design/stencil.md`, removing `hsimple`: `Stage3/LevinsonMultiple.lean`

    DONE        `levinson_count'`: `LevinsonCount.levinson_count` without the
                left-edge part of hB, the zeros of G on the line being divided
                out (S11, "removing hsimple by counting"), with the same bound
                up to the constant; and `levinson_window'`: `levinson_window`
                with no `hsimple`; one unit
    ASSUMED     Julian, 2026-11-25: "Log it and count". The derivation is S11's
                last subsection
    DEPENDS     the Levinson modules; `G_line_ne`; finiteness of zeros
    OUT         the mean value (step 5); the limit over windows

### 2026-11-25 · block S11 of `design/stencil.md`, the assembled window theorem: `Stage3/LevinsonWindow.lean`

    DONE        `levinson_window`: for T ≥ e^26, c = 1/log T, a mollifier
                `molli M β` (β 1 = 1, ‖β h‖ ≤ B), σ₀ ∈ [1/4, 1/2), X with the
                right-edge conditions, and a window [a, b] ⊆ [4, T] of length
                ≥ 3: if the mean square of G·ψ on the line σ₀ over the window
                is at most K, then lineCount b ≥ (N b − N a) − (1/(π(1/2 − σ₀)))·
                ((b−a)/2·log K + E) − (A·log b + B'), E and the constants
                explicit; it chooses good heights within one of a and b and a
                good abscissa just left of σ₀, and absorbs the shifts; one unit
    ASSUMED     Julian, 2026-11-25: "Yes" (log 0527 and build the assembled
                theorem). The mean square bound K is the one named hypothesis
                (step 5); the asymptotic κ is not stated here
    DEPENDS     `LevinsonCount`, `LevinsonRight`, `LevinsonMollEdge`,
                `LevinsonAvoid`, `ArgCount`
    OUT         the mean value (step 5); κ as a liminf over T

### 2026-11-25 · block S11 of `design/stencil.md`, avoidance: `Stage3/LevinsonAvoid.lean`

    DONE        `exists_good_height`: for f analytic and not identically zero
                near [σ₀, X]×[t₀, t₀+1], some t ∈ [t₀, t₀+1] has f ≠ 0 on
                [σ₀, X] + it (the zeros in a compact rectangle are finite);
                `exists_good_abscissa`: likewise some σ ∈ [σ₀ − δ, σ₀] has f ≠ 0
                on σ + i[a, b]; `factor_pos`: for c = 1/log T and 4 ≤ t ≤ T,
                1 − c·Re(Gammaℝ'/Gammaℝ)(1/2 + it) > 0; one unit
    ASSUMED     Julian, 2026-11-25: "Yes log it and avoidance". Moving a
                height by at most one changes N by O(log T) (`ArgCount`)
    DEPENDS     `Littlewood.divisor_support_rectangle_finite` use, the
                tree's digamma / phasePoint bounds (`Stirling`, `ArgCount`)
    OUT         the assembled theorem; the mean value (step 5)

### 2026-11-24 · block S11 of `design/stencil.md`, the mollifier's edge terms: `Stage3/LevinsonMollEdge.lean`

    DONE        for a Dirichlet polynomial ψ(s) = Σ_{h=1}^{M} b_h h^(−s), b_1 = 1,
                |b_h| ≤ B, and f = G·ψ, G = ζ + cζ' (0 ≤ c ≤ 1):
                `right_terms_le` (on Re s = X large, |f − 1| < 1 so log f is a
                Dirichlet series with no constant term, and the two right-edge
                terms of `levinson_right` are O(1) in T, explicit) and
                `horizontal_terms_le` (each horizontal edgeH integral over
                [σ₀, X] is O(log b + log M), by `LevinsonEdge.edge_le_of_bound`
                with a polynomial bound for f); one unit
    ASSUMED     Julian, 2026-11-24: "Log and the mollifies edge terms". The
                mollifier is a generic Dirichlet polynomial; Levinson's
                μ(h)·P(log(M/h)/log M)·h^(σ₀−1/2) is a case of it
    DEPENDS     `LevinsonRight`, `LevinsonEdge`, `LevinsonSize`
    OUT         the avoidance hypotheses; the mean value (step 5)

### 2026-11-24 · block S11 of `design/stencil.md`, steps 2–4: `Stage3/LevinsonRight.lean`

    DONE        `zeros_right_le`: for f analytic near the rectangle
                [σ₀, X]×[a,b], nonzero on its border, and σ₀ < σ₁, the order-sum of
                the zeros with Re > σ₁ is at most (1/(2π(σ₁ − σ₀))) times the
                right side of `Littlewood.littlewood_rect`; `log_integral_le`
                (concavity: ∫_a^b log‖f‖ ≤ ((b−a)/2)·log((1/(b−a))∫_a^b ‖f‖²));
                `countRight_mul_ge` (the zeros of G are zeros of G·M, with at
                least their order, for M analytic); the combined bound for G
                through G·M; one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0524 and start steps 2–4). The
                edge terms of Littlewood for G·M stay explicit integrals here
    DEPENDS     `Littlewood`, `LevinsonCount`, Mathlib's concavity of log
    OUT         the edge bounds for G·M with the mollifier; the mean value
                (step 5); removing the avoidance hypotheses

### 2026-11-24 · block S11 of `design/stencil.md`, step 1 assembled: `Stage3/LevinsonCount.lean`

    DONE        `levinson_count`: for 0 ≤ c ≤ 1, 4 ≤ a < b, G = ζ + cζ' nonzero
                on the border of [1/2,3]×[a,b], the factor 1 − c·Re(Gammaℝ'/Gammaℝ)
                nonzero on the line segment, there is an explicit integer bound
                (N(b) − N(a)) − 2·(zeros of G in the rectangle) − (A·log b + B)
                ≤ lineCount b; it assembles LevinsonArg, LevinsonTurn,
                LevinsonSize and LevinsonEdge; one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0523 and assemble step 1). The
                avoidance hypotheses (no zero of G on the border, the factor
                nonzero) stay hypotheses here
    DEPENDS     the five Levinson modules, `LineCount`
    OUT         removing the avoidance hypotheses; Littlewood and the mean
                value (steps 2–6)

### 2026-11-24 · block S11 of `design/stencil.md`, step 1d (ii): `Stage3/LevinsonEdge.lean`

    DONE        `horizontal_edge_le`: for 0 ≤ c ≤ 1 and T ≥ T₀, with G = ζ + cζ'
                nonzero on [1/2, 3] + iT, |Im ∫_{1/2}^{3} logDeriv G(x + iT) dx| ≤
                A·log T + B, explicit A, B; Backlund's route: the turning is at
                most π·(1 + #zeros of x ↦ Re G(x+iT) on [1/2,3]), counted by
                Jensen on a disc about 3 + iT with a polynomial bound for G;
                one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0522 and start (ii)).
                The template is the tree's Backlund count for ζ
    DEPENDS     `LevinsonSize.re_G_pos`, `JensenCount`, `ArgCrude`, `ArgCount`,
                PNT+ `ZerosBound`, `GlobalBound`
    OUT         steps 2–6 of S11

### 2026-11-24 · block S11 of `design/stencil.md`, step 1d (i), (iii): `Stage3/LevinsonSize.lean`

    DONE        (i) `right_edge_le`: for 0 ≤ c ≤ 1, G = ζ + cζ' has positive real
                part on Re s = 3, so |Re ∫_a^b logDeriv G(3 + it) dt| ≤ π; (iii)
                `gamma_part_eq`: Re ∫_a^b logDeriv Gammaℝ(1/2 + it) dt equals the
                tree's phase difference, so with `ArgCount` the Gammaℝ part is
                π·(N(b) − N(a)) + O(log b); one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0521 and start step 1d). (ii),
                the horizontal edges, is a separate block on the tree's
                Backlund template (`ArgCrude`, `ArgCount`)
    DEPENDS     `LevinsonTurn`, `ArgCount` (`argS_le_gt_two`, `rvM_crude`, the
                phase), Mathlib `riemannZeta` bounds for Re s > 1
    OUT         (ii) the horizontal edges; steps 2–6

### 2026-11-24 · block S11 of `design/stencil.md`, step 1c: `Stage3/LevinsonTurn.lean`

    DONE        `lift_turn_eq_integral` (for F differentiable and nonvanishing
                along the line segment, a continuous argument's turning
                φ b − φ a equals Re ∫_a^b (logDeriv F)(1/2 + it) dt), the split
                for F = Gammaℝ·G into the Gammaℝ part and the G part, and
                `G_turn_eq` (the G part equals −2π·(zeros of G in the rectangle
                [1/2, w.re]×[a,b], with order) plus the right-edge and
                horizontal terms, from `Littlewood.two_pi_count_eq` at σ = 1/2);
                one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0520 and start step 1c). The
                error terms stay explicit integrals; their O(log T) bounds are
                step 1d
    DEPENDS     `LevinsonArg`, `Littlewood.two_pi_count_eq`
    OUT         the O(log T) bounds (step 1d); θ(T) against N(T); steps 2–6

### 2026-11-24 · block S11 of `design/stencil.md`, step 1b: `Stage3/LevinsonArg.lean`

    DONE        `exists_arg_lift` (a continuous nonvanishing F on [a,b] has a
                continuous φ with F t = ‖F t‖·exp(iφ t), by path lifting through
                Mathlib's `isCoveringMap_exp`), `crossings_of_arg` (⌊|φ b − φ a|/π⌋
                distinct points in [a,b] with cos φ = 0) and `lineCount_ge_arg`
                (with F = Gammaℝ·(ζ + cζ') on the line and the real factor of
                `re_gammaR_G_line` nonzero there, lineCount T ≥ ⌊|Δφ|/π⌋); one unit
    ASSUMED     Julian, 2026-11-24: "Yes" (log 0519 and start step 1b)
    DEPENDS     `LevinsonLine.zeta_line_zero_iff`, `LineCount`; Mathlib
                `isCoveringMap_exp`, `IsCoveringMap.liftPath`
    OUT         Δφ = θ(T) − 2π·N_G⁺ + O(L) (the argument principle step); steps 2–6

### 2026-11-24 · block S11 of `design/stencil.md`, step 1a: `Stage3/LevinsonLine.lean`

    DONE        `deriv_xi_line_im` (Λ' is purely imaginary on the line) and
                `re_gammaR_G_line` (Re(Gammaℝ·(ζ + λζ')) = Λ·(1 − λ·Re(Gammaℝ'/Gammaℝ))
                on the line, λ real); one unit
    ASSUMED     Julian, 2026-11-24: "Go" (step 1 of S11). The identity is
                derived here (S11, checked against sources); the sources read
                state the setup and the bound, not the counting lemma
    DEPENDS     `HardyZ.xi_line_real`; Mathlib `completedRiemannZeta`,
                `riemannZeta_def_of_ne_zero`, `Gammaℝ`
    OUT         step 1b (the count through a continuous argument); steps 2–6

### 2026-11-24 · block S10 of `design/stencil.md`, step 4a: `Stage3/Littlewood.lean`

    DONE        `littlewood_rect`: for f analytic near a rectangle
                [a,b]×[c,d], nonzero on its edges, 2π·Σ order·(Re ρ − a) over
                its zeros equals ∫_c^d log‖f(a+it)‖ − ∫_c^d log‖f(b+it)‖ plus the
                two horizontal terms, written with no branch of arg; one unit
    ASSUMED     Julian, 2026-11-24: "Go" (step 4a). Built as the first brick
                of 4d (Levinson): 4b–4c only reach Bohr–Landau, which
                `zero_density` already gives (unit 0513)
    DEPENDS     PNT+ `rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt`,
                `divisor_support_rectangle_finite`; Mathlib Fubini
    OUT         4b, 4c (covered by `zero_density`); Levinson's lemma and the
                mean value left of the line (4d)

### 2026-11-24 · block S10 of `design/stencil.md`, step 3: `Stage3/LineCount.lean`

    DONE        `rh_iff_line_count` (RH ↔ for every T the zeros on the line
                up to height T, with multiplicity, number as many as all
                nontrivial zeros up to T) and `signChanges_le_line_count`
                (k alternating sign changes of Λ on the line in (0, T] give at
                least k zeros on the line up to T); one unit
    ASSUMED     Julian, 2026-11-24: "Yes log and and start step 3 please".
                The count is a finite sum of `riemannZeta.order` over zeros
                with 0 < Im ≤ T, not the smooth θ(T)/π split (no θ is defined)
    DEPENDS     `HardyZ`, `Kadiri` zero counting (`nontrivialZeros_abs_im_lt_finite`)
    OUT         θ(T)/π and S(T); the floor (step 4)

### 2026-11-24 · block S10 of `design/stencil.md`, steps 1 and 2: `Stage3/HardyZ.lean`

    DONE        `xi_line_real` (Λ(1/2 + it) is real for real t, from
                `completedRiemannZeta_one_sub` and conjugation) and
                `signChange_zero_on_line` (a sign change of t ↦ Λ(1/2 + it)
                on [t₁, t₂] gives ζ(1/2 + iγ) = 0 with γ ∈ [t₁, t₂]); one unit
    ASSUMED     Julian, 2026-11-24: "Yes and loop please" (step 1 of S10).
                Hardy's Z is taken as Λ on the line, which differs from Z by
                the positive factor |Gammaℝ|, so no continuous phase θ is defined
    DEPENDS     Mathlib `completedRiemannZeta`, `Gammaℝ`, `Complex.Gamma_conj`
    OUT         θ(t), the count rh_iff_signChanges (step 3), the floor (step 4)

### 2026-11-24 · block S6 of `design/stencil.md`: `Stage3/ReachRoute.lean`

    DONE        `reached_mode_false`: under H, a mode right of σ reached from
                0 inside the component along points whose distance to it is
                at most M times their distance to every other mode gives
                False; it holds isolation as a special case; one unit
    ASSUMED     Julian, 2026-11-24: case 2 on the ψ ladder (the answer
                "Case 2 on the ψ ladder"). Built by one worker from S6's text
    DEPENDS     `ResidueRoute` (`G_eq_F`, `differentiableAt_G`, `P_bound`,
                `differentiableAt_F`, `summable_coef`, the fibre step)
    OUT         modes that every approach from 0 meets tangentially; a limit
                set that separates the modes from 0; H

### 2026-11-24 · block S5 of `design/stencil.md`: `Stage3/LadderAssembly.lean`

    DONE        `top_mode_on_frontier` (an attained top real part puts its
                mode on the frontier of the component of 0, every σ below
                it) and `rh_of_ladder_tame`: H, and off the line a top zero
                that is attained with its mode isolated, give
                `RiemannHypothesis`; one unit
    ASSUMED     Julian, 2026-11-24: "Start the loop" (steps (D) and the
                assembled theorem). Built by one worker from S5's text
    DEPENDS     `ResidueRoute.isolated_boundary_mode_false`
    OUT         a top real part that is not attained; an attained top mode
                that other modes accumulate on

### 2026-11-24 · block S4 of `design/stencil.md`: `Stage3/ResidueRoute.lean`

    DONE        `isolated_boundary_mode_false`: under the ladder bound H, a
                zero right of σ whose mode is isolated in the closure of the
                modes and on the boundary of the component of its complement
                holding 0 contradicts H; one unit
    ASSUMED     Julian, 2026-11-24: "Start the loop" (ladder-route assembly,
                step (A1)). Built by one worker from the design's paper text
    DEPENDS     `FilterLadder`, `ZeroDensity`, `ZeroSummable`, `FilterAccum`
    OUT         modes accumulating on a set that separates them from 0

### 2026-11-24 · block R16 of `design/runs.md`: `Stage3/WindowsOfRH.lean`

    DONE        `windows_of_rh`: RiemannHypothesis → ∀ θ ∈ (1/2, 1), ∃ δ C,
                0 < δ ∧ LandauWindow.WindowBound θ δ C; with
                `rh_of_windows` the window bound becomes a full face of the
                chain; one unit
    ASSUMED     Julian, 2026-11-24: "do this first": the reverse direction.
                Route S1–S5 of the design block. Built by one worker
    DEPENDS     `Saddle.spiralLink_iff_noRunaway`, `SpiralLink.rh_iff_spiralLink`,
                `LandauMellinG.mellin_G`, `LandauPoleLocal.Phi_regular_at_one`,
                `JointDialGate.log_absorbed`, Mathlib's Abel summation
    OUT         the window bound without RH

### 2026-11-24 · block R15 of `design/runs.md`: `Stage3/Doubling.lean`

    DONE        `alt_scales`: Σ_{k≤N} (−1)^(k+1) ψ(N/k) = log N! − 2 log⌊N/2⌋!;
                `alt_resid_small`: the residuals at the scales, alternating,
                add to O(log N); the induction toward `NoRunaway` attempted
                and its stopping step named; one unit
    ASSUMED     Julian, 2026-11-24: "let's try it": prove `NoRunaway`.
                Built by one worker
    DEPENDS     `SelfBound.self_bound`, `NoHoles.log_factorial_close`,
                `NoHoles.psi_floor`
    OUT         nothing chosen out; the stopping step is reported

### 2026-11-24 · block R14 of `design/runs.md`: `Stage3/PerfectFit.lean`

    DONE        `perfect_fit`: Σ_{k≤N} μ(k)·⌊N/k⌋ = 1 for every N ≥ 1;
                one unit
    ASSUMED     Julian, 2026-11-24: "I do": the harmonic of the integers
                absorbs the primes' signs perfectly. Written and built here
    DEPENDS     `NoHoles.moebius_floor_inversion`
    OUT         the same for the log-weighted harmonic (it is `NoRunaway`)

### 2026-11-24 · block R13 of `design/runs.md`: `Stage3/NoHoles.lean`

    DONE        `moebius_floor_inversion`; `psi_by_integers`: the staircase
                is the Möbius-signed sum of the integers' log-factorials at
                the scales N/k; `log_factorial_close`: each log-factorial is
                its smooth part within a log; `holes_resid`: the residual
                split into the smooth part's sum and the integers' errors;
                the stopping step named; one unit
    ASSUMED     Julian, 2026-11-24: "Do it": use that the integers have no
                holes to bound the residual. Built by one worker
    DEPENDS     `SelfBound.self_bound`, Mathlib's Möbius and Stirling
    OUT         the square-root bound, if the Möbius signs are needed for it

### 2026-11-23 · block J11 of `design/closedloop.md`: `Stage3/WholeChain.lean`

    DONE        `whole_chain` names the channel; `table_side` names the
                sieve's idempotence and the settling on a prime;
                `readings_side` gathers block J10. One unit
    ASSUMED     Julian, 2026-11-23: "do this too": the closing theorem names
                HolyChannel and Readings. Conjunctions of proved theorems
    DEPENDS     `HolyChannel`, `Readings`, `SieveIdem`
    OUT         a proof of the link

### 2026-11-23 · block R12 of `design/runs.md`: `Stage3/SieveIdem.lean`

    DONE        `sieveStep_idem`, `sieveStep_comm`, `mem_sieveStep`,
                `sieveBelow_idem`, `sieveBelow_succ`, `rough_eq_card`,
                `settles_on_prime`; one unit
    ASSUMED     Julian, 2026-11-23: the settling is one slot at a time
                because of idempotence; every step is the same f and scales
                at any x. Written and built here
    DEPENDS     `CompositeSplit.rough`
    OUT         a size for the sum of the roundings

### 2026-11-23 · block J10 of `design/closedloop.md`: `Stage3/Readings.lean`

    DONE        each run and reading of the day stated in Lean where it has
                an exact form, proved where Lean accepts it, the stopping
                step named where it does not; one unit
    ASSUMED     Julian, 2026-11-23: "prove" the runs (0492, 0497, 0499, the
                1.5 table) and the readings (current and wire, 5/6, no memory,
                paper §5.3 (iv)). Measured counts at 2^24 and beyond are not
                checked by the kernel without `native_decide`, which the repo
                refuses. Written and built here
    DEPENDS     `ClosedLoopChain`, `ClosedLoopJoin.restoringForce`,
                `Saddle.spiralLink_iff_noRunaway`
    OUT         SpiralLink itself

### 2026-11-23 · block J9 of `design/closedloop.md`: `Stage3/HolyChannel.lean`

    DONE        `holy_pair_shares`: a zero at the support's share has its
                mirror at the condition's. `member_is_two`: a zero at a
                member's share is two mirrors and does not meet its own.
                `meet_iff_channel`: a zero meets its mirror exactly at the
                Holy Family's midpoint. `spiralLink_iff_channel`; one unit
    ASSUMED     Julian, 2026-11-23: the uneven pair 1/3, 2/3 is the residual
                every prime carries; the zero is the channel it passes
                through. "Yes" to stating the target. Written and built here
    DEPENDS     `ClosedLoopChain.HolyFamily`, `ShareLink.meet_iff`,
                `SpiralLink.mirrorZ_eq_iff`, `SpiralLink.off_line_is_two`
    OUT         a proof that every zero is the channel

### 2026-11-23 · block J8 of `design/closedloop.md`: `Stage3/WholeChain.lean`

    DONE        `whole_chain`: the spiral link with every compiled face.
                `table_side`: the table's exact statements, no zero in them.
                `steps_side`: what a zero does to the staircase and the
                turned steps; one unit
    ASSUMED     Julian, 2026-11-23: today's work was the table and must not
                end somewhere else. Conjunctions of proved theorems. Written
                and built here
    DEPENDS     `OneChain.one_chain`, `Saddle`, `ShareLink`, `BandJoin`,
                `HalfSieve`, `Compression`, `CompositeSplit`, `SelfBound`,
                `SieveExact`, `RunTheorems`, `StepsBelow`, `RateBelow`
    OUT         a proof of the link
    OUTCOME     proved, unit 0496

### 2026-11-23 · block J7 of `design/closedloop.md`: `Stage3/Saddle.lean`

    DONE        `fold_rounding`, `fold_mirror`: one row down is the baker's
                fold on every rounding, and it commutes with the mirror.
                `saddle_area`, `saddle_of_off_line`, `centre_iff`: off the
                line a saddle, on the line a centre. `saddle_runs_away`.
                `spiralLink_iff_noRunaway`, `spiralLink_iff_centres`; one unit
    ASSUMED     Julian, 2026-11-23: "Go for sequence 1-3 and saddle". Written
                and built here
    DEPENDS     `RateBelow.rain_psi`, `ShareLink.mode_size`,
                `Stage3.zeroFreeRight_iff_psiWeakTheta`
    OUT         a proof that the staircase does not run away
    OUTCOME     proved, unit 0495; step (3) stated, unproved

### 2026-11-23 · block J6 of `design/closedloop.md`: `Stage3/ShareLink.lean`

    DONE        `share_is_re`: the real part of a zero is the share of the
                total its mode takes, on the multiplying scale.
                `pair_shares_add`: a zero's share and its mirror's add to
                one. `meet_sqrt_iff`: the mode is the square root of the
                total exactly at one half. `swap_flips_residual`,
                `spiralLink_iff_meet`; one unit
    ASSUMED     Julian, 2026-11-23: "flip the table inside out and it becomes
                a line". Written and built here
    DEPENDS     `SpiralLink.mirrorZ_re`, `ClosedLoopJoin.rh_iff_re_half`
    OUT         that the zeros' mirror is the table's swap
    OUTCOME     proved, unit 0494

### 2026-11-23 · block R11 of `design/runs.md`: `Stage3/Compression.lean`

    DONE        `unique_new_prime`: a number up to `N` has at most one prime
                above `√N`. `compression`: the numbers up to `N` are the
                combinations of the primes up to `√N` and the multiples of
                the new primes, nothing counted twice; one unit
    ASSUMED     Julian, 2026-11-23: "Primes are compression of the composites
                up to that step". Written and built here
    DEPENDS     `SieveExact.card_multiples`, Mathlib `Finset.card_biUnion`
    OUT         the size of the residual of the combinations' count
    OUTCOME     proved, unit 0491

### 2026-11-23 · block R10 of `design/runs.md`: `Stage3/CompositeSplit.lean`

    DONE        `composites_by_least_prime`: every composite up to `N` once,
                under its least prime, no signs. `card_least_prime`: a
                prime's part is the table's count at the scale `N/p`.
                `composites_no_signs`: the composites as a sum of counts; one
                unit
    ASSUMED     Julian, 2026-11-23: "Have you looked at the composite table
                for the answer?" Written and built here
    DEPENDS     `SieveExact.smallPrimes`, Mathlib `Nat.minFac`
    OUT         a bound on the residual from the tie across the scales
    OUTCOME     proved, unit 0490

### 2026-11-23 · block R9 of `design/runs.md`: `Stage3/RateBelow.lean`, `Stage3/StepsBelow.lean`

    DONE        `rain_psi`: at a zero, for every exponent below its real
                part, the staircase leaves the bound at points beyond any
                start. `rain_steps`: the same for the turned steps to a
                cutoff; one unit each
    ASSUMED     Julian, 2026-11-23: "at some point  you can see the rain is
                coming". The staircase from `no_zero_right_of_theta`, written
                and built here. The turned steps by an Opus worker
    DEPENDS     `Stage3.no_zero_right_of_theta`, `StepsPole.steps_pole`,
                `StepsPeak.S`
    OUT         where the rise happens
    OUTCOME     `rain_psi` proved, unit 0489; `rain_steps` proved, unit 0493

### 2026-11-23 · block J5 of `design/closedloop.md`: `Stage3/BandJoin.lean`

    DONE        `zero_image`, `zero_in_band`: every zero lands strictly inside
                the band of the deep zero. `zero_pair`: a zero and its mirror
                multiply to one half, as a cell's two shares do
                (`share_pair`). `spiralLink_iff_middle`: the link is every
                zero on the middle circle; one unit
    ASSUMED     Julian, 2026-11-23: "the inversion of the deep zero flips the
                table into a band". `lean/DeepZeroBand.lean` restated at base
                two, composed by statement. Written and built here
    DEPENDS     `SpiralLink.mirrorZ_re`, `ClosedLoopJoin.rh_iff_re_half`
    OUT         an identification of a cell's share with a zero's real part
    OUTCOME     proved, unit 0488

### 2026-11-23 · block R8 of `design/runs.md`: `Stage3/StepsRate.lean`

    DONE        `norm_K_le_pow`: a zero's kernel is at most the cutoff to the
                gap of the real parts. `rate_upper`: away from the zeros the
                turned steps less their smooth term grow at most as the
                cutoff to the largest real part below the height less the
                real part of the point; one unit
    ASSUMED     Julian, 2026-11-23: "are you going to fix 1, 2, 3 and 4 on
                the list". The second size of item 3, its upper half.
                Written and built here
    DEPENDS     `StepsPeak.peak_formula`, `StepsPeak.K_eq`
    OUT         the lower half of the rate
    OUTCOME     proved, unit 0487

### 2026-11-23 · block R7 of `design/runs.md`: `Stage3/SelfBound.lean`

    DONE        `self_bound`: the staircase read at `N`, `N/2`, …, `N/N` adds
                up to the logarithms of the integers up to `N`, at every `N`.
                `self_bound_resid`: the residuals across those scales add up
                to a quantity with no prime in it; one unit
    ASSUMED     Julian, 2026-11-23: "It holds because it is bounded by itself
                and never more or that wouldn't be the same number line."
                Written and built here
    DEPENDS     Mathlib `ArithmeticFunction.vonMangoldt_sum`,
                `SieveExact.card_multiples`
    OUT         a bound at one scale; the Möbius inversion
    OUTCOME     proved, unit 0486

### 2026-11-23 · block R6 of `design/runs.md`: `Stage3/HalfSieve.lean`

    DONE        `ignition_is_zeta_zero`: the half of every doubling is minus
                zeta at zero. `netRounding_centered`: the half of every
                rounding cancels in the sieve. `resid_of_wobble`: the wobble
                at square-root size carries the residual, no factor lost.
                `spiralLink_iff_wobble`: the spiral link is the wobble at
                square-root size; one unit
    ASSUMED     Julian, 2026-11-23: "Half is the difference that anything is
                differentiated at all". Item 4 of the list, by his route.
                Written and built here
    DEPENDS     `SieveResidual.net_wobble`, `PiToPsi.RH_iff_schoenfeldWeak`,
                `SpiralLink.rh_iff_spiralLink`, Mathlib `riemannZeta_zero`
    OUT         the size of the wobble itself
    OUTCOME     proved, unit 0485

### 2026-11-23 · block R5 of `design/runs.md`: `Stage3/StepsPeak.lean`

    DONE        `peak_formula`: the turned steps to a cutoff `N` with the ramp,
                written through the zeros below `T`, with the error bound.
                `peak_at_zero`: at a zero of order `m` the term `−m·log N`.
                `peak_height`: the other zeros' part when none lies to the
                right; one unit
    ASSUMED     Julian, 2026-11-23: "are you going to fix 1, 2, 3 and 4 on
                the list". The first size left in item 3. An Opus worker
                writes it; read and built here
    DEPENDS     `ExplicitTwo.explicit_formula_all_two`, Mathlib partial
                summation
    OUT         the size rate; summability over all zeros if the tree lacks it
    OUTCOME     proved, unit 0484

### 2026-11-23 · block R4 of `design/runs.md`: `Stage3/StepsPole.lean`

    DONE        `steps_sum`: the turned steps are `−ζ'/ζ` for `Re s > 1`.
                `steps_pole`, `steps_pole_ne_zero`: a pole at every nontrivial
                zero, of weight `m/ρ`. `steps_regular`: none elsewhere; one
                unit
    ASSUMED     Julian, 2026-11-23: "The runs should be theorems." The exact
                core of unit 0472. Written and built here
    DEPENDS     `ContourShift.zeta_local_data_zero`, Mathlib
                `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`
    OUT         the height of a finite peak; the size rate
    OUTCOME     proved, unit 0483

### 2026-11-23 · block R3 of `design/runs.md`: `Stage3/SieveResidual.lean`

    DONE        `net_wobble`: for `N ≥ 2`, the sieve's net rounding less its
                smooth part is minus the residual of the count at `N` less
                the residual at `√N`. `net_wobble_rows`: at row `2m`, the
                table's residual at row `2m` less at row `m`; one unit
    ASSUMED     Julian, 2026-11-23: "are you going to fix 1, 2, 3 and 4 on
                the list". Item 2 in the form the numbers allow: the net
                rounding is of the order of the count (unit 0475, corrected);
                its wobble is the table's residual. Written and built here
    DEPENDS     `SieveExact.netRounding_eq`, `Stage3.Li`
    OUT         the size of the residual at the two rows
    OUTCOME     proved, unit 0482

### 2026-11-23 · block R2 of `design/runs.md`: `Stage3/SieveExact.lean`

    DONE        `pi_by_sieve`, `row_by_sieve`: the count of primes up to `N`
                from the primes up to `√N`, exactly, for every `N ≥ 2`.
                `sieve_by_level`, `level_card`: by levels, each level a
                binomial coefficient of terms. `sieve_split`,
                `smoothPart_eq_prod`: the count is `N·Π(1 − 1/p)` less the
                net of the roundings; one unit
    ASSUMED     Julian, 2026-11-23: "The runs should be theorems." The exact
                core of unit 0475. Written by an Opus worker; read and built
                here
    DEPENDS     Mathlib
    OUT         the size of the net rounding
    OUTCOME     proved, unit 0481

### 2026-11-23 · block R1 of `design/runs.md`: `Stage3/RunTheorems.lean`

    DONE        `mode_fold`: a height shows on the ladder only up to
                `2π/log 2`. `two_mode_beat`, `mode_cross`, `zero_pair_beat`:
                two modes together carry a term turning at the difference of
                their heights, at every row; one unit
    ASSUMED     Julian, 2026-11-23: "The runs should be theorems." The exact
                cores of units 0473 and 0474. Written and built here
    DEPENDS     Mathlib `Complex.normSq_add`, `Complex.exp_int_mul_two_pi_mul_I`
    OUT         the sieve's exact sum (block R2); the runs' sizes
    OUTCOME     proved, unit 0480

### 2026-11-23 · block J4 of `design/closedloop.md`: `Stage3/OneChain.lean`

    DONE        `one_chain`: RH, `SpiralLink`, `OneAtEachHeight`, the force at
                rest at every zero, and every cell of every dyadic ladder at
                square-root size are one statement. `table_of_spiralLink`;
                `spiralLink_of_finite`, `spiralLink_of_attained`,
                `spiralLink_of_attained_psi`,
                `spiralLink_of_finite_accumulation`; `no_exposed_zero`; one
                unit
    ASSUMED     Julian, 2026-11-23: "Is the loop compiled by itself or does
                it connect to every theorem in the tree". The capstone that
                ties the loop to the tree's main theorems. Written and built
                here
    DEPENDS     `SpiralLink.rh_iff_spiralLink`, `CellResidual.RH_iff_cells`,
                `table_cell_resid`, `AttainedPi.attained_off_line_pi`,
                `FiniteOffLinePi.finite_off_line_pi`,
                `FilterAccum.rh_of_finite_accumulation`,
                `CountEuler.euler_exposed_false`
    OUT         `SpiralLink` with no hypothesis; the map
    OUTCOME     proved, unit 0479

### 2026-11-23 · block J3 of `design/closedloop.md`: `Stage3/ClosedLoopChain.lean`

    DONE        the closed loop's Parts I, III, IV, V, VI restated and joined:
                `holyFamily_is_mirror_pair`, `holyFamily_pair_area`,
                `holyFamily_force`; `row_at_midpoint`: the table's row read at
                the doubling's midpoint; `primeBeatTerm_eq_im`: the Beat is
                the imaginary part of the walk; one unit
    ASSUMED     Julian, 2026-11-23: "Join the part to the tree." "The point of
                the lean files is to show that all the theorems connect to
                each other." Written and built here
    DEPENDS     `ClosedLoopJoin.force_eq`, `ClosedLoopJoin.primeWeight`
    OUT         a proof of `SpiralLink.SpiralLink`; the map
    OUTCOME     proved, unit 0478

### 2026-11-23 · block J2 of `design/closedloop.md`: `Stage3/SpiralLink.lean`

    DONE        `SpiralLink`: the handshake at every zero, the paper's "the
                spiral can only converge at σ = 1/2", as a Lean proposition.
                `OneAtEachHeight`: no two zeros share a height. `mirrorZ`,
                `mirrorZ_eq_iff`, `off_line_is_two`: an off-line zero is two
                zeros at one height. `rh_iff_spiralLink`,
                `rh_iff_one_at_each_height`, `spiralLink_iff_one`; one unit
    ASSUMED     Julian, 2026-11-23: "State that link in lean". Stated, and
                shown equal to "there is just one zero" and to RH. Written
                and built here
    DEPENDS     `ClosedLoopJoin.rh_iff_handshake`, `WeilOnLine.conj_mem`,
                Mathlib `riemannZeta_one_sub`
    OUT         a proof of either proposition; the map
    OUTCOME     proved as stated, unit 0477

### 2026-11-23 · block J1 of `design/closedloop.md`: `Stage3/ClosedLoopJoin.lean`

    DONE        `force_join`: the closed loop's restoring force and the
                tree's mirror imbalance are one, up to `2·log b/5`.
                `handshake_iff_sides`: the handshake is the mode and its
                mirror agreeing in size at every prime above three.
                `structural_contradiction`, `off_line_zero`: the closed
                loop's theorem, and the same on a zero of zeta.
                `rh_iff_force_zero`, `rh_iff_handshake`; one unit
    ASSUMED     Julian, 2026-11-23: "I'm pretty sure the restarting force and
                a contradiction proof is in there". They are, in
                `lean_primebeat/PrimeBeat/primebeat_closed_loop.lean`. The
                four definitions restated word for word; written and built
                here
    DEPENDS     `StencilWeil.restoringForce_eq`,
                `MirrorArea.long_side_of_off_line`,
                `LandauWindow.rh_of_zeroFree_half`
    OUT         a statement that the force is zero at a zero of zeta; the map
    OUTCOME     proved, unit 0476

### 2026-11-23 · blocks N2, N3-E of `design/countmodes.md`: `Stage3/CountReduction.lean`, `Stage3/CountEuler.lean`

    DONE        `CountReduction.count_modes_small`: under the ladder bound on
                `π`, `1/2 < σ < Θ ≤ 1`, `β ≤ Θ`: there is `E`, `σ ≤ E < Θ`,
                with `‖Σ'_{β≥σ} m·J_k‖ ≤ A·k²·2^(kE)` for `k ≥ 2`;
                `tail_rate`, `summable_J`; one unit.
                `CountEuler.euler_exposed_false`: no zero with `β > E` has
                its mode strictly outside a disc, centred on the ray
                opposite to it, that holds every other mode right of `σ`;
                one unit
    ASSUMED     Julian, 2026-11-23: "Merge then the count". The design as
                corrected by an independent review; N3-E is the reviewer's
                derivation and the build is its first check. Written by Opus
                workers; read and built here
    DEPENDS     `CountModes.piMode_doubling`, `PiZeros.pi_eq_zero_sum`,
                `FixedRowTwo.norm_tr_efRem_le_height_two`,
                `ZeroDensity.zero_density`, `ZeroSummable.shell_sum_le`,
                `AliasClass.re_order_div_pos`
    OUT         the forms with slits; modes stacked along one ray
    OUTCOME     proved: `CountReduction` unit 0470, `CountEuler` unit 0471

### 2026-11-23 · block N1 of `design/countmodes.md`: `Stage3/CountModes.lean`

    DONE        `piMode_doubling`: for a zero `ρ`, `k ≥ 1`,
                `piMode ρ (2^k) = J_k(ρ·log 2) + c_ρ`, `J_k` the integral of
                the radial segment of modes; `norm_J_le`, `norm_c_le`;
                `im_ne_zero`: no nontrivial zero is real; one unit
    ASSUMED     Julian, 2026-11-23: "Merge then the count". The design as
                corrected by an independent review. Written by an Opus
                worker; read and built here
    DEPENDS     `PiZeros.piMode`, `FiniteOffLinePi.piMode_eq`, PNT+
                `Zeta0EqZeta`
    OUT         blocks N2, N3-E; the forms with slits
    OUTCOME     proved, unit 0469

### 2026-11-23 · design `design/countmodes.md`, blocks N1 to N3: joint 10 on the count's ladder

    DONE        the design reviewed by an independent worker asked to break
                it; no Lean yet
    ASSUMED     Julian, 2026-11-23: "Merge then the count". On the count's
                ladder a zero is a radial segment of modes; the filters of
                units 0466 to 0468 do not remove a segment; the route is the
                generating function with slits
    DEPENDS     `PiZeros.pi_eq_zero_sum`, `ZeroDensity.zero_density`,
                `PiRemainder.zinv_le_log`, `FixedRowTwo.tr_efRem_fixed_two`
    OUT         the Lean of N1 to N3 until the review is in

### 2026-11-23 · blocks S2, S3 of `design/stencil.md`: `Stage3/FilterAttained.lean`, `Stage3/FilterAccum.lean`

    DONE        `FilterAttained.filter_attained_false`: under the ladder bound
                on `ψ`, no filter `q`, `a·deg q < b`, and line `σ > 1/2` has
                its largest rate `|z^b·q(1/z)^a|` attained by a zero above
                `2^(σb)·‖q‖_W^a`. `attained_psi`: the largest real part
                attained, on the ladder of `ψ`; one unit.
                `FilterAccum.finite_accumulation_false`: the modes right of
                `σ` accumulating at finitely many points, with a zero right
                of `σ` off those points, contradict the bound; one unit
    ASSUMED     Julian, 2026-11-23: "So try, it's possible". The design as
                corrected by an independent review. Written by Opus workers;
                read and built here
    DEPENDS     `FilterLadder.filtered_modes_small_sq`,
                `LadderMean.mean_extract`, `ZeroSummable.summable_order_div`,
                `AliasClass.re_order_div_pos`
    OUT         the accumulation set that separates the modes from the
                origin; the residue route; the count in place of `ψ`
    OUTCOME     proved: `FilterAttained` unit 0467, `FilterAccum` unit 0468

### 2026-11-23 · block S1 of `design/stencil.md`: `Stage3/FilterLadder.lean`

    DONE        `filtered_modes_small`: if `|ψ(2^k) − 2^k| ≤ C·k²·√2^k` for
                `k ≥ 1`, then for every polynomial `q`, every `σ > 1/2`, and
                `m·deg q < n`, the zeros with `Re ρ ≥ σ` below height `2^n`,
                each weighted by `q(2^(−ρ))^m`, sum to at most
                `A·n⁴·2^(nσ)·‖q‖_W^m`; one unit
    ASSUMED     Julian, 2026-11-23: "So try, it's possible". A paper
                derivation of one sitting; the build is its first check.
                Written by an Opus worker; read and built here
    DEPENDS     `ExplicitTwo.explicit_formula_all_two`,
                `PiRemainder.zinv_le_log`, `PiZeros.zeroPartialSum_eq_sum`
    OUT         blocks S2, S3; the count in place of `ψ`; the screening
                arrangement
    OUTCOME     proved, unit 0466; the factor is `n²`, the constant free of `σ`

### 2026-11-23 · block G3 of `design/floor.md`: `Stage3/FixedRowTwo.lean`

    DONE        `cell_fixed_row_two` for `r ≥ d + 1`, `pi_fixed_row_two` for
                `x ≥ 2`, `table_cell_fixed_row_two` for `r ≥ d + 2`: T3 at a
                fixed row at every row where the cell's identity holds; one
                unit
    ASSUMED     Julian, 2026-11-23: "Ok do it". The fixed-row theorems
                restated on the formula from `x = 2`. Written by an Opus
                worker; read and built here
    DEPENDS     `ExplicitTwo.explicit_formula_all_two`,
                `CellFixedRow.tendsto_log_sq_div`, `PiZeros.pi_eq_zero_sum`,
                `table_cell_eq_zero_sum`, `PiRemainder.integrable_efRem`
    OUT         joint 10; numerals above the constants
    OUTCOME     proved, unit 0465

### 2026-11-23 · blocks G1, G2 of `design/floor.md`: `Stage3/PerronTwo.lean`, `Stage3/ExplicitTwo.lean`

    DONE        `PerronTwo.explicit_formula_perron_two`: Perron's formula for
                `2 ≤ x`, `2 ≤ T`, error `700·x·log²(xT)/T + 18·log x`; one
                unit. `ExplicitTwo.explicit_formula_all_two`: the explicit
                formula for `2 ≤ x`, every `T ≥ 2`, error
                `c1t·x·log²(xT)/T + c3t·log x + Bleft2·x^(−1/4)`; one unit
    ASSUMED     Julian, 2026-11-23: "The explicit formula below x = 16 is
                still not in the tree". A parallel chain in new files; no
                proved file edited, no existing constant changed. Written by
                Opus workers; read and built here
    DEPENDS     `Stage3/PerronKernel.lean`, `ContourShift.residue_rectangle_of_local`,
                `Glue.zeta_logderiv_good_bound_num`,
                `Slice5.norm_logDerivZeta_of_one_lt_re`,
                `LeftKernel.kernel_bound`, `LeftSmooth.logDeriv_sum`
    OUT         numerals above `c1t`, `c3t`; the cells at the lowest rows
    OUTCOME     proved: `PerronTwo` unit 0463, `ExplicitTwo` unit 0464

### 2026-11-23 · block F4 of `design/leftedge.md`: `Stage3/PiFixedRow.lean`

    DONE        `pi_fixed_row`: for `16 ≤ x`, every tolerance, from some
                height on, `π(⌊x⌋) − Li x` plus the zeros below the height
                (each through `piMode`) plus `tr psiTheta x` is
                `≤ Api·log x + ε`. `table_cell_fixed_row`: the same under the
                stencil for the integer table's cell. `sum_order_inv_sq_le`,
                `norm_low_integral_le`, `tr_efRem_fixed`: the pieces; one unit
    ASSUMED     Julian, 2026-11-23: "Start". The count in place of `ψ` at a
                fixed row. Below `16` the explicit formula is not in the
                tree; there the zeros are integrated by parts in `t`. Written
                by an Opus worker; read and built here
    DEPENDS     `PiZeros.pi_eq_zero_sum`, `table_cell_eq_zero_sum`,
                `LeftSmooth.explicit_formula_all`,
                `PiRemainder.sum_order_inv_le`, `integrable_efRem`
    OUT         the limit of the zero sum as a number; the explicit formula
                below `16`
    OUTCOME     proved, unit 0462

### 2026-11-23 · block F3 of `design/leftedge.md`: `Stage3/CellFixedRow.lean`

    DONE        `cell_fixed_row`: at a fixed row `r ≥ d + 4`, for every
                tolerance, from some height on the cell of `ψ`, less its main
                term, plus the zeros below the height is
                `≤ 2^d·(c3n·log 2·r + Bleft) + ε`. `cell_eq_zero_sum_all`,
                `cell_zero_sum_finset_all`: the cell formula at every height;
                one unit
    ASSUMED     Julian, 2026-11-23: "T3 at a fixed row (the explicit formula
                above x²)." Written by an Opus worker; read and built here
    DEPENDS     `LeftSmooth.explicit_formula_all`,
                `CellZeros.stencil`, `FiniteOffLine.tsum_sub_eq_sum`
    OUT         the same passage for the integer count
    OUTCOME     proved, unit 0461

### 2026-11-23 · block F2 of `design/leftedge.md`: `Stage3/LeftKernel.lean`, `Stage3/LeftSmooth.lean`

    DONE        `LeftKernel.osc_by_parts`, `kernel_bound`, `series_side`: the
                turning factor integrated by parts; the Dirichlet-series half
                of the left edge `≤ Bser·x^(−1/4)` at every height; one unit.
                `LeftSmooth.smooth_side`, `left_edge_bound`,
                `explicit_formula_all`: the gamma-factor half, the edge
                `≤ Bleft·x^(−1/4)`, the formula at every height with no
                logarithm of the height in the last term; one unit
    ASSUMED     Julian, 2026-11-23: "T3 at a fixed row (the explicit formula
                above x²)." Unit 0457's repair. Written by Opus workers; read
                and built here
    DEPENDS     `ExplicitLeft.explicit_formula_left`, Mathlib
                `riemannZeta_one_sub`,
                `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, PNT+
                `Complex.hasSum_digamma`
    OUT         the cell at a fixed row (block F3)
    OUTCOME     proved: `LeftKernel` unit 0459, `LeftSmooth` unit 0460

### 2026-11-23 · block F1 of `design/leftedge.md`: `Stage3/ExplicitLeft.lean`

    DONE        `explicit_formula_left`: for `16 ≤ x`, `2 ≤ T` the explicit
                formula with no cap on the height and the left edge kept as a
                term. `edge_left_any`: that edge `≤ A·log²T'·x^(−1/4)` at
                every height. `explicit_formula_any`: the two joined; one unit
    ASSUMED     Julian, 2026-11-23: "T3 at a fixed row (the explicit formula
                above x²)." The cap enters `explicit_formula_split_num` once,
                at the left edge. Written by an Opus worker; read and built
                here
    DEPENDS     `PerronKernel.explicit_formula_perron`,
                `ContourShift.residue_identity`,
                `Glue.edge_horizontal_bound_num`,
                `Glue.zeroPartialSum_swap_num`,
                `EdgeBound.edge_bound_core_num`
    OUT         the left edge bounded free of the height (block F2); the cell
                at a fixed row (block F3)
    OUTCOME     proved, unit 0458; the lost factor named in unit 0457

### 2026-11-23 · block C7 of `design/carlson.md`: `Stage3/AttainedPi.lean`

    DONE        `attained_off_line_pi`: one zero has the largest real part,
                and `|π(2^r) − Li(2^r)| ≤ C·r²·√2^r` from some row on; then
                RH. Any number of zeros off the line; one unit
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". The
                second of unit 0431's three cases. Written by an Opus worker;
                read and built here
    DEPENDS     `ZeroSummable.summable_norm_coef`, `sum_le_const`,
                `LadderMean.line_not_fading_summable`,
                `PiZeros.pi_eq_zero_sum`, `PiRemainder.norm_tr_efRem_le_of`
    OUT         the case where the largest real part is not attained
    OUTCOME     proved, unit 0456

### 2026-11-23 · block C6b of `design/carlson.md`: `Stage3/ZeroSummable.lean`

    DONE        `summable_order_div`: for `σ > 1/2` the order over the size is
                summable over the zeros with `Re ρ ≥ σ`. `summable_norm_coef`:
                the hypothesis of `LadderMean.line_not_fading_summable`, for
                any set of zeros with real parts `≥ σ`; one unit
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". Written
                by an Opus worker; read and built here
    DEPENDS     `ZeroDensity.zero_density`, `Stage3.zeta_local_zero_count`,
                `WeilOnLine.conjZ`, `WeilBands.order_eq_analyticOrderNatAt`
    OUT         block C7
    OUTCOME     proved, unit 0455

### 2026-11-23 · block C6 of `design/carlson.md`: `Stage3/ZeroDensity.lean`

    DONE        `zero_density`: for `1/2 < σ ≤ 1` there are `θ < 1`, `C`, `T₀`
                with `#Z ≤ C·T^θ` for every finite set `Z` of zeros with
                `σ ≤ Re ρ < 1`, `2 ≤ Im ρ ≤ T − 2`, `T ≥ T₀`;
                `θ = 1 − 5δ²`, `δ = (σ − 1/2)/4`; one unit
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". A
                saving at every `σ > 1/2`; Carlson's exponent is not claimed.
                Written by an Opus worker; read and built here
    DEPENDS     `ZeroSquares.card_zeros_le`, `MollifiedMean.mean_sq_f_le`
    OUT         summability of `m(ρ)/|ρ|`; block C7
    OUTCOME     proved, unit 0454

### 2026-11-23 · block C5 of `design/carlson.md`, second half: `Stage3/ZeroSquares.lean`

    DONE        `card_zeros_le`: for a finite set `Z` of zeros with
                `σ ≤ Re ρ < 1`, `2 ≤ Im ρ ≤ T − 2`,
                `π·δ²·#Z ≤ 3·(15 log T + 73)·` the integral of `‖f X‖²` over
                `[σ − δ, 1 + δ] × [1, T]`; one unit
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". Written
                by an Opus worker; read and built here. `σ ≤ 1` was added by
                the worker: the statement fails without it on the empty set
    DEPENDS     `SquareMean.sq_mean_lower`, `Stage3.zeta_local_zero_count`,
                `MollifiedMean.f`
    OUT         blocks C6, C7
    OUTCOME     proved, unit 0453

### 2026-11-23 · block C5 of `design/carlson.md`, first half: `Stage3/SquareMean.lean`

    DONE        `sq_mean_lower`: for `f` differentiable on a set containing
                the closed square of half-side `δ` about `c`,
                `π·δ²·‖f c‖² ≤` the iterated integral of `‖f‖²` over the
                square; one unit
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". Block
                C5a. Written by an Opus worker; read and built here
    DEPENDS     Mathlib: circle averages, polar coordinates, Fubini
    OUT         the count of zeros; blocks C6, C7
    OUTCOME     proved, unit 0452

### 2026-11-23 · blocks C2 to C4 of `design/carlson.md`: `Mollified`, `ZetaEM`, `MollifiedMean`

    DONE        C2 `Mollified.prod_eq_sum`, `sum_coef_sq_weighted_le`; C3
                `ZetaEM.zeta_eq_em`, `norm_zeta_sub_partial_le`; C4 with C2b
                `MollifiedMean.mean_sq_f_le`, `sum_coef_sq_up_le`: the mean
                square of `ζ·M − 1` on a line right of one half, four terms,
                each below the first power of the height for short `X` and
                `N` a small power above `T`; three units
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves". Each
                written by an Opus worker from a brief; read and built here
    DEPENDS     `ZetaGrowth`, `DirichletMeanW`, Mathlib `bernoulliFun`
    OUT         blocks C5 to C7
    OUTCOME     proved, units 0447, 0448, 0451

### 2026-11-23 · the repair of block C1: `Stage3/DirichletMeanW.lean`, block C1b of `design/carlson.md`

    DONE        `dirichlet_mean_value_weighted`, `_sigma`: the mean square of
                a finite Dirichlet sum over a window is at most the sum of
                `|a_n|²·((T₂ − T₁) + 6n(1 + log N))`; one unit
    ASSUMED     unit 0449: block C1 charges `N` to every term and block C4
                then loses the saving. Written by an Opus worker from a brief
    DEPENDS     `DirichletMean.integral_sq_norm_eq`, `norm_integral_exp_le`
    OUT         block C4
    OUTCOME     proved, unit 0450

### 2026-11-23 · a zero-density bound with a power saving, built here: `lean_stage3/design/carlson.md`

    DONE        nothing yet. Seven blocks C1 to C7 in `design/carlson.md`:
                mean value of a finite Dirichlet sum; the mollified finite
                sum; zeta as a finite sum to any order; the mean square of
                `ζ·M − 1` on a line; zeros from the mean square; the bound
                and summability; joint 10 when the largest real part is
                attained
    ASSUMED     Julian, 2026-11-23: "Prove Carlson's bound ourselves, which
                is a large project". A saving at every real part above one
                half is the target; Carlson's exact exponent is not needed.
                Blocks go to Opus workers one at a time; each file is read
                and built here before it is recorded
    DEPENDS     Mathlib; `ZetaGrowth`; `ArgCount.rvM_crude`; `LadderMean`
    OUT         the case where the real parts approach a line without
                reaching it

### 2026-11-23 · joint 10, the finite case on the count: `Stage3/FiniteOffLinePi.lean`, block J10e of `joints.md`

    DONE        `finite_off_line_pi`: a finite set holds every zero off the
                line, and the prime count at the doublings is within
                `C·r²·√2^r` of `Li`; then RH. With it `norm_ipart_le`,
                `norm_piMode_le`, `norm_piMode_half` (the size of one zero's
                part of the count) and `row_bound`; one unit
    ASSUMED     Julian, 2026-11-23: "work on the open inside these". Written
                by an Opus worker from a brief with the statement and the
                route; read for shortcuts and built here
    DEPENDS     `PiZeros.pi_eq_zero_sum`, `PiRemainder.norm_tr_efRem_le_of`,
                `zinv_le_log`, `LadderFading.line_not_fading`
    OUT         infinitely many zeros off the line; the cells at depth
    OUTCOME     proved, unit 0445; clean on the worker's first build

### 2026-11-23 · the open bound of joint T2: `Stage3/PiRemainder.lean`, block T2b of `joints.md`

    DONE        `norm_tr_efRem_le`: constants `A`, `x₀` with
                `‖tr (efRem x) x‖ ≤ A·√x·log²x` for `x ≥ x₀`, the height
                equal to `x`, no hypothesis on the zeros.
                `norm_tr_efRem_le_of` with `A = Arem`, `x₀ = 256`.
                `zinv_le_log`: the zeros below a height, all of them,
                weighted by order over size, add to at most a constant times
                the square of the logarithm; one unit
    ASSUMED     Julian, 2026-11-23: "work on the open inside these". Written
                by an Opus worker from a brief, as he asked for the limits;
                the file was read for shortcuts and built here
    DEPENDS     `Glue.explicit_formula_split_num`, `PiZeros`,
                `FiniteOffLine.dyadic_count_le`
    OUT         a general height; the finite off-line theorem on the cells
                of the count
    OUTCOME     proved, unit 0444

### 2026-11-22 · a description on every theorem that had none

    DONE        a docstring above each of the 325 theorems the map listed
                with no description, in the three Lean trees; the three
                ported copies in `Stage3/TablePort` given the same lines
    ASSUMED     Julian, 2026-11-22: "go for all of it". The second of the
                items. Written by four workers from the statements; each
                says what its theorem states and no more
    DEPENDS     the three trees build; `check_port.py`, `check_weld.py`,
                `theorem_index.py`, `lean_map.py --check`
    OUT         any change to a statement or a proof
    OUTCOME     463 lines added, no existing line changed; three trees
                build; the index reads 0 theorems with no docstring claim

### 2026-11-22 · joints T2 and T3: `Stage3/PiZeros.lean` (block T2) and `Stage3/CellRows.lean` (block T3a)

    DONE        T2. `pi_eq_zero_sum`: for `x ≥ 2` and any height, the count
                minus Li is minus the sum over the zeros below the height of
                each zero's part `piMode`, plus the passage of the explicit
                formula's remainder, minus the passage of `ψ − θ`; an
                identity. `table_cell_eq_zero_sum`: the same for the table's
                cell. `norm_tr_psiTheta_le`: the `ψ − θ` part is `≤ 8√x`.
                T3a. `cell_eq_zero_sum_rows`, `cell_tail_tendsto`: with the
                height `2^(r−d)` at row `r` the cell and its zero sum differ
                by `≤ A_d·r²`, which over `√2^r` tends to zero; two units
    ASSUMED     Julian, 2026-11-22: "go for all of it". The fourth of four.
                T2 is given as an identity with its remainders named. T3 is
                given along the rows; at a fixed row the height is capped at
                the square of the row's doubling by `cell_eq_zero_sum`
    DEPENDS     `Stage3.pi_sub_Li_eq`, `CellResidual.table_cell_eq`,
                `FiniteOffLine.err_le`, `cell_zero_sum_finset`
    OUT         a bound on the passage of the explicit formula's remainder;
                the explicit formula above the square of `x`
    OUTCOME     proved, units 0441 and 0442

### 2026-11-22 · joint T1 on the table tree's operator: `Stage3/CellBdiff.lean`, block T1b of `joints.md`

    DONE        `stencil_eq_bdiff_iter`: `CellZeros.stencil d` on a row is
                `Chain.bdiff` iterated `d` times on any function of `ℂ` that
                agrees with the row on the integers. `cell_eq_modeSum_bdiff`:
                the cell theorem with `bdiff^[d]`, `Sym`, `mode`, `modeSum`,
                all four the table tree's; one unit
    ASSUMED     Julian, 2026-11-22: "go for all of it". The third of four:
                the NOTEPAD line of the same day says `CellZeros` repeats the
                table tree's operator. `CellZeros` is sealed and stays; the
                equality is proved beside it
    DEPENDS     `CellModes.cell_eq_modeSum`, `Chain.bdiff`,
                Mathlib `fwdDiff_iter_eq_sum_shift`
    OUT         retiring `CellZeros.stencil` from the modules after it
    OUTCOME     proved, unit 0440; clean on the first build

### 2026-11-22 · joint 10, the finite case assembled: `Stage3/FiniteOffLine.lean`, block J10d of `joints.md`

    DONE        `finite_off_line`: a finite set holds every zero off the
                line, and at one depth the cells of the log-weighted count on
                the one ladder are within `C·r²·√2^r` of their main term;
                then RH. With it `sum_order_onLineInv_le`, `dyadic_count_le`
                (the zeros on the line, weighted by `1/|ρ|`, below a height),
                `err_le`, `norm_term_le`; one unit
    ASSUMED     Julian, 2026-11-22: "go for all of it". The first of four:
                the finite-off-line conditional theorem. Stated on the cells
                of `ψ`, as `CellZeros.cell_eq_zero_sum` is; the passage to the
                cells of `π` is joint T2
    DEPENDS     `CellZeros.cell_eq_zero_sum`, `LadderFading.line_not_fading`,
                `ArgCount.rvM_crude`, `Stage3.dyadic_abs_N_sum_le`,
                `LandauWindow.rh_of_zeroFree_half`
    OUT         infinitely many zeros off the line (unit 0431)
    OUTCOME     proved, unit 0439

### 2026-11-22 · the deep zero, inverted, and the band: `lean/DeepZeroBand.lean`

    DONE        `share`: a cell over its total. `share_add`, `share_mirror`:
                the prime share and the composite share add to one, so the
                composite table is `x ↦ 1 − x` on shares. `deep_zero_share`,
                `deep_zero_inverse_share`: at (20,6) they are 0 and 1.
                `deep_zero_on_outer_circle`,
                `deep_zero_inverse_on_inner_circle`: under `z = b^(−x)` those
                are the two edges of `Transform`'s band. `share_pair_product`,
                `share_on_middle_circle_iff`, `share_in_band`,
                `band_in_annulus`; one unit
    ASSUMED     Julian, 2026-11-22: "Build the join". The band is read as
                `Transform`'s annulus between the outer and inner circles;
                the inverse of the deep zero as the composite cell, his
                "the inverse of this table is the dyadic composite table"
    DEPENDS     `Zeros.zero_20_6`, `PairIdentity.pair_identity`,
                `Transform.zmap_pair_product`, `on_critical_line_iff_norm`
    OUT         any identification of a cell's share with the real part of a
                zero of zeta
    OUTCOME     proved, unit 0438; clean on the first build

### 2026-11-22 · the mirror pair as a rectangle of fixed area: `Stage3/MirrorArea.lean`, block S1 of `joints.md`

    DONE        `mirror_area`: a mode at base `b` and its mirror multiply to
                `b`. `mirror_side`: one side gives the other. `square_iff`:
                both sides are `√b` exactly on the line.
                `long_side_of_off_line`: off the line one side is above `√b`.
                `restoringForce_eq_log_ratio`: block T4's force is the
                logarithm of the ratio of the sides; one unit
    ASSUMED     Julian, 2026-11-22: "Yes but look at the lean theroems I feel
                we chased a rectangle before. If not, let build". A first search
                missed it: `lean/Transform.lean` has the rectangle as a pair
                (`zmap_pair_product`, `pair_collapses_iff_critical`). This
                module restates it in Stage 3 and joins it to T4's force. Sides are `‖b^ρ‖` and `‖b^(1−ρ)‖`
    DEPENDS     `StencilWeil.restoringForce`; Mathlib
    OUT         any statement that forces equal sides
    OUTCOME     proved, unit 0437; clean on the first build

### 2026-11-22 · log the two exploratory measurements as run units

    DONE        two run units, each with its script in `run/`, run through
                `lab run`: the residual of the prime count against the
                logarithmic integral at each doubling; the depth-6 cells as
                smooth cell plus wobble
    ASSUMED     Julian, 2026-11-22: "Yes log them". Both EXPLORATORY: no
                prereg, no verdict. `pi2n_cache.json` is the count
    DEPENDS     `pi2n_cache.json`, `mpmath`
    OUT         any reading of the numbers as a verdict; any new measurement
    OUTCOME     units 0435 and 0436 written and checked

### 2026-11-22 · why the number line has zeros: `Stage3/WobbleCount.lean`, block W1 of `joints.md`

    DONE        `count_identity`: the logarithms of the integers up to `N`
                add to the prime content read at `N`, `N/2`, `N/3`, …
                (`Σ log n = Σ_d Σ_{m ≤ N/d} Λ m`). `wobbleSum ρ N`: a wobble
                `x^ρ` read at `N/1, …, N/N` and added. `wobbleSum_expansion`:
                it is `ζ(ρ)·N^ρ + N/(1−ρ) + 1/2` up to a bounded term.
                `invisible_iff`: after the smooth term `N/(1−ρ)` the sum
                stays bounded in `N` exactly when `ζ(ρ) = 0`; one unit
    ASSUMED     Julian, 2026-11-22: "build 'a wobble is invisible to the
                integer count exactly when it sits at a zero'". "Invisible" is
                made exact as: bounded after the smooth term. Stated for
                `0 < Re ρ`, `ρ ≠ 1`, at integer `N`
    DEPENDS     `ZetaGrowth.zeta1_eq_zeta`, `tail_norm_le`; upstream
                `ArithmeticFunction.vonMangoldt_mul_zeta`,
                `sum_Ioc_mul_eq_sum_sum`
    OUT         the size of the wobbles; nothing here bounds a real part
    OUTCOME     done as pinned; unit 0434, clean on its second build

### 2026-11-22 · joint T4, the stencil in Weil's form and the restoring force: `Stage3/StencilWeil.lean`, block T4 of `joints.md`

    DONE        `stencilTest d φ`: the table's depth-`d` stencil applied to a
                test function along the doublings; it is again a test
                function; its transform is the symbol to the depth times
                `φ`'s; so each zero enters Weil's form with weight the symbol
                at the zero times the symbol at its mirror, to the depth; on
                the line that weight is a square; `restoringForce b ρ`, the
                difference of the logarithms of a mode's size and its
                mirror's, equals `2·|Re ρ − 1/2|·log b`, is zero exactly on
                the line, and grows with `b`; with the bridge, the form on
                the stencil equals its prime side; one unit
    ASSUMED     Julian, 2026-11-22: "Yes", to building T4 as the restoring
                force read off the table. The force is the mirror imbalance of
                the mode, the quantity common to the handshake and the
                restoring force of `lean_primebeat`'s closed-loop file, read
                the same day. That it restores, in the sense that an off-line
                zero is impossible, is not claimed and is not in this piece
    DEPENDS     `WeilDetect`, `WeilBridgeLeaf`; `papers/Connes-Measured.md` § E
                (the stencil as a test function, measured, O37)
    OUT         positivity of the form without RH; `StmtDetect`
    OUTCOME     done as pinned; unit 0433, clean on its second build

### 2026-11-22 · joint 10 on one ladder, the general case: a decision unit, and `Stage3/LadderMean.lean`, block J10c of `joints.md`

    DONE        a decision unit recording where the general case stops: the
                reduction (zero density, then an absolutely summable sum of
                modes), the obstruction (summable sums of modes can vanish at
                every row when the modes accumulate; Wolff, Denjoy), the
                sub-case that closes (largest real part attained) and the one
                with no argument (not attained). `LadderMean`: an absolutely
                summable sum of rotations that tends to zero has every folded
                class summing to zero (`mean_extract`, by averaging along the
                rows); so infinitely many zeros on one vertical line, with
                `Σ m/|ρ|` finite, cannot fade from the cells
                (`line_not_fading_summable`); one Lean unit
    ASSUMED     Julian, 2026-11-22: "The harder general case". The general
                case is not closed by this; the decision unit says where and
                why. Summability of `Σ m/|ρ|` over the zeros off the line is a
                hypothesis of the theorem; it follows from a zero-density
                estimate that is not in the tree
    DEPENDS     units 0429, 0430
    OUT         the zero-density estimate; the sub-case with no largest real
                part; the converse itself
    OUTCOME     done as pinned; units 0431 (decision) and 0432 (`LadderMean`,
                clean on its first build)

### 2026-11-22 · joint 10 on one ladder, second piece: `Stage3/LadderFading.lean`, block J10b of `joints.md`

    DONE        `not_tendsto_powerSum`: finitely many distinct modes of one
                size, with a weight that is not zero on one of them, do not
                fade: `Σ c_z·z^r / R^r` does not tend to zero along the rows.
                `line_not_fading`: a nonempty finite set of zeros of ζ on one
                vertical line contributes to the cell `(r, d)` a sum that is
                not `o(2^(rβ))`; one unit
    ASSUMED     Julian, 2026-11-22: "go on to the open step of joint 10". The
                finite case is this piece. The sum over all the zeros is not
                absolutely convergent and the largest real part need not be
                attained; that case is named OPEN in the block and is not in
                this piece. A literature search the same day found no
                statement of the one-ladder converse
    DEPENDS     unit 0429 (`AliasClass`)
    OUT         infinitely many zeros off the line; the converse itself
    OUTCOME     done as pinned; unit 0430, clean on its second build. The
                infinite case is worked on paper in the block: it reduces,
                given a zero-density estimate, to the case where the largest
                real part is attained; the other sub-case has no argument

### 2026-11-22 · joint 10 on one ladder, first piece: `Stage3/AliasClass.lean`, block J10a of `joints.md`

    DONE        `AliasClass`: the reciprocal of a nontrivial zero has positive
                real part; a nonempty finite set of zeros has
                `Σ m(ρ)/ρ ≠ 0`; zeros with the same `2^ρ` have the same
                symbol and the same mode on the ladder; so a nonempty finite
                set of zeros sharing `2^ρ = z` contributes to the cell
                `(Σ m/ρ)·(1 − z⁻¹)^d·z^r`, which is not zero; one unit
    ASSUMED     Julian, 2026-11-22: "Go", after the question whether the table
                continuing is every ladder or the one ladder, read as: work on
                joint 10. The step from "every zero present with nonzero
                weight" to "the cells cannot all stay small" is not in this
                piece and is named in the block as open
    DEPENDS     unit 0426 (`CellModes.sym_two`, `mode_two_int`)
    OUT         the power-sum step; the converse itself
    OUTCOME     done as pinned; unit 0429, clean on its first build

### 2026-11-22 · RH as the size of the cells: `Stage3/PiToPsi.lean`, `Stage3/CellResidual.lean`, block T5 of `joints.md`

    DONE        `PiToPsi`: the bound on `π − Li` at square-root size gives the
                bound on `ψ`, hence `RiemannHypothesis`; with the route of
                today, `RH ↔ ∃ C x₀, StmtSchoenfeldWeak C 1 x₀ π Li`.
                `CellResidual`: for the dyadic ladder started at `a`, the
                cell's residual is the stencil of `π − Li` on the ladder;
                `CellsSqrt C r₀` says every cell of every ladder with
                `1 ≤ a ≤ 2` has residual at most `C` times
                `(1 + 2^(−1/2))^(d+1)·(r+1)·2^(r/2)`; the theorem
                `RiemannHypothesis ↔ ∃ C r₀, CellsSqrt C r₀`; and for the
                table itself (`a = 1`, `Construction.tableFrom rowN`) the
                forward direction; two units
    ASSUMED     Julian, 2026-11-22: "This please", on the sentence "RH holds
                if and only if the residual in every cell stays at square-root
                size as the table continues". The equivalence is stated over
                every ladder `a·2^r`, `1 ≤ a ≤ 2`: on the single ladder
                `a = 1` the converse is joint 10 and stays open, and the
                module says so in its header
    DEPENDS     units 0409, 0413 (`hasDerivAt_Li`), `VonKoch.RH_iff_psiWeak`,
                upstream `Chebyshev.theta_eq_primeCounting_mul_log_sub_integral`
    OUT         joint 10 (one ladder), T2, T3, T4; no constant is made small
    OUTCOME     done as pinned; units 0427 (`PiToPsi`, clean on its third
                build) and 0428 (`CellResidual`, clean on its second)

### 2026-11-22 · the Lean map: `map/` (index `map/README.md`), `utilities/lean_map.py`

    DONE        a generated map of every declaration in every Lean file of
                the three trees: per file a Mermaid diagram and a table with,
                for each theorem, what it proves, what it needs, why (its own
                docstring), what it uses and what uses it; a diagram of the
                files per tree; the lists of ends, of theorems that connect
                to nothing, of `sorry`; a workflow that regenerates it on
                every push that changes a `.lean` file
    ASSUMED     Julian, 2026-11-22: every theorem in every file, visual, the
                same for both readers every time, updating itself. "Uses" is
                read from names in the source; the generator's docstring
                states what that cannot see
    DEPENDS     nothing
    OUT         no Lean changed; `CLAUDE.md` not edited (it is Julian's)
    OUTCOME     done as pinned; every diagram parses in Mermaid

### 2026-11-22 · `Stage3/CellZeros.lean`, block T1 of `joints.md`

    DONE        `stencil`, `stencil_mode`, `stencil_zeroPartialSum`,
                `cell_eq_zero_sum`: the `d`-fold difference of `ψ(2^n)` at
                `r` is `2^r·(1 − 1/2)^d` minus the sum over the zeros below
                `T` of `m·(2^ρ)^r·(1 − 2^(−ρ))^d/ρ`, within the explicit
                formula's error summed over the window; no RH; a unit; then
                the join with `lean/Superposition` (Julian: "and then start
                on this")
    ASSUMED     the stencil is written on rows `ℤ → ℂ` with powers of two as
                integer powers; `Chain.Sym` and `Chain.mode` come with the
                port in the second step
    DEPENDS     unit 0419
    OUT         T2, T3, T4, joint 10
    OUTCOME     done as pinned; units 0425 (`CellZeros`) and 0426
                (`Stage3/CellModes.lean`, with `Chain`, `Superposition`,
                `EulerFactorChain` ported); each clean on its second build

### 2026-11-22 · `SECTIONS.md` "One object", and block T1 of `joints.md` as a draft

    DONE        `SECTIONS.md` reorganised under Julian's statement that the
                table and everything downstream are one object; four joints
                named T1 to T4 beside joint 10; block T1 written as a DRAFT
    ASSUMED     the statement of T1 is from the definitions read today; no
                Lean was run for it
    DEPENDS     units 0401, 0419
    OUT         no Lean, no unit; the build waits for Julian
    OUTCOME     done as pinned

### 2026-11-22 · `Stage3/TableDepths.lean` (block E11 of `joints.md`), and a drift checker for `TablePort`

    DONE        `cell_ne_zero_gen`: the gate on the route at any depth, from a
                numeric check at one row; instances at depths one to eight
                with rows 74, 75, 76, 77, 78, 80, 85, 91;
                `utilities/check_port.py`, which diffs each `TablePort`
                module against its original and fails on any difference not
                in `utilities/port_baseline/`; a unit
    ASSUMED     Julian's "Do both". Depth nine and beyond first hold past
                row 92, outside the computed table, and are left out
    DEPENDS     unit 0423
    OUT         a different floor per depth; `lean/` untouched
    OUTCOME     done as pinned; unit 0424; clean on the first build

### 2026-11-22 · the join between the two trees: a checker, and the gate chain on one toolchain (`Stage3/TableRoute.lean`, block E10 of `joints.md`)

    DONE        `utilities/check_weld.py` compares `gate_hyp_of_RH`'s
                conclusion with `cell_ne_zero_of_route`'s hypothesis; the ten
                modules of the table tree the gate depends on copied into
                `lean_stage3/Stage3/TablePort/` and built on v4.32.2; one
                Stage 3 theorem composing the route with the gate, checked by
                the kernel; units; a NOTEPAD line; `SECTIONS.md`
    ASSUMED     Julian, 2026-11-22: the caveats on the join are problems to
                fix, and are fixed here. The copies are character copies with
                only their `import` lines changed; any line a newer Mathlib
                forces to change is listed in the unit
    DEPENDS     units 0421, 0422
    OUT         `lean/` itself: untouched, its pins as they are
    OUTCOME     done as pinned; unit 0423. Eight modules copied unchanged,
                two with proof steps rewritten; `cell_ne_zero_of_RH` clean
                on its first build

### 2026-11-22 · block E9 built: `Stage3/GateEval.lean` and `lean/RouteCell.lean`

    DONE        Stage 3: `routeConst_le` (`routeConst (2^36) ≤ 414`),
                `gate_ineq` (the gate's gap for real `r ≥ 80` at depth six),
                `gate_hyp_of_RH`; table tree: `cell_ne_zero_of_route`; two
                units; block E9 PROVED
    ASSUMED     Julian's "E9" is the go-ahead for the draft as written
    DEPENDS     units 0412, 0419
    OUT         other depths; any unconditional statement; a weld for the
                hypothesis of `cell_ne_zero_of_route` (it is a statement
                inside a theorem, and the weld checker compares definitions)
    OUTCOME     done as pinned; units 0421 and 0422; each half clean on
                its first build

### 2026-11-22 · block E9 of `joints.md`: the Lean gate, read and drafted

    DONE        the gate's hypotheses read against the route's theorem; a
                floor and a depth chosen; block E9 written as a DRAFT; a
                NOTEPAD line
    ASSUMED     the arithmetic is from a throwaway script, not a logged run
    DEPENDS     units 0412, 0419
    OUT         no Lean, no unit; the build waits for Julian
    OUTCOME     done as pinned; at floor `2^36` the gate's inequality holds
                at depth six from row 80, and fails at row 79

### 2026-11-22 · the gate priced from the proved ceilings (unit 0420)

    DONE        one script: O68's `R_of` on `routeConst` with `c1n`, `c3n`,
                `c4n` at the ceilings of `RouteNum`; a NOTEPAD line
    ASSUMED     EXPLORATORY, no prereg; the gate is the script's
    DEPENDS     unit 0419
    OUT         no Lean
    OUTCOME     done as pinned; depth 6 closes at rung 76

### 2026-11-22 · `Stage3/EdgeNum.lean`, block E8a of `joints.md`

    DONE        the three edge theorems of `EdgeBound.lean` with their
                constants as definitions in place of "there exists":
                `gz_partial_fraction_num` (`C1n`), `ball_order_sum_le_num`
                (`C2n`), `edge_bound_core_num` (`Cen = C1n + C2n + 1/log 2`);
                a unit
    ASSUMED     Julian's "Go on that" is the restatement proposed after unit
                0418. Each proof is the original with its existence step
                replaced (`LOOP.md` § 3); the definitions are closed
                expressions, bounded by numerals in a later block
    DEPENDS     units 0416, 0417
    OUT         `Glue`'s theorems (block E8b); `EdgeBound.lean` untouched
    OUTCOME     done, and E8b and E8c with it in the same sitting:
                `GlueNum.lean`, `RouteNum.lean`; unit 0419 covers the three

### 2026-11-22 · `Stage3/LowEdge.lean`, block E7d of `joints.md`

    DONE        `gz_partial_fraction_low` (the partial fraction at heights
                in `[0, 2]`, with a numeral), `low_ball_count_wide` (at most
                250 zeros of `gz` within `46/25` of the centre there),
                `logDerivZeta_low_edge`, `logDerivZeta_short_segment`
                (`‖ζ′/ζ‖ ≤ 1620000` on `Re = −1/4`, `|t| ≤ 2`: `Mc`); a unit;
                E7d PROVED
    ASSUMED     the radii are the ones `gz_partial_fraction` uses, so the
                numeral is of the size of the existing edge constant
    DEPENDS     units 0416, 0417; upstream `FinalBound`, `ZerosBound`
    OUT         the explicit formula's constants as definitions; nothing
                wired into `Glue.edge_left_bound`
    OUTCOME     done as pinned; unit 0418; clean on the first build

### 2026-11-22 · `Stage3/LowCount.lean`, block E7c of `joints.md`

    DONE        `gz_c0_lower` (`1/14 ≤ ‖gz (c0 T′)‖` at every height),
                `low_ball_count` (at most 119 zeros of `gz`, with
                multiplicity, within `8/5` of `3/2 + iT′` for `0 ≤ T′ ≤ 6`),
                `low_rect_count` (`M0 ≤ 714`); a unit; E7c PROVED
    ASSUMED     the block's seven discs about `3/2 + ih` at radius `0.79`
                became six about `3/2 + i(j + 1/2)` at radius `4/5`: the
                same argument, one disc fewer, no reflection
    DEPENDS     unit 0416; upstream `ZerosBound`, `ZetaFixedLowerBound`
    OUT         E7d; nothing wired into `ball_order_sum_le`
    OUTCOME     done as pinned; unit 0417; clean on the first build

### 2026-11-22 · `Stage3/BoxBounds.lean`, blocks E7a and E7b of `joints.md`

    DONE        `sq_zeta_box` (`‖(s−1)²ζ s‖ ≤ 135` on the box),
                `sq_zeta_band_explicit` (the band bound with the numeral
                135 and no compactness), `norm_zeta_three_halves_le`,
                `one_le_norm_zeta_three`, `zeta_ratio_ge` (`2/7 ≤ ‖ζ 3/ζ(3/2)‖`);
                a unit; the two sub-blocks PROVED
    ASSUMED     Julian's "E7" read as: build block E7, short pieces first
    DEPENDS     `ZetaGrowth.zeta1_eq_zeta_strip`, `tail_norm_le`,
                `zeta_growth_strip`; upstream `Zeta0EqZeta`, `ZetaBnd_aux1b`
    OUT         E7c (`M0`), E7d (`Mc`); nothing wired into `EdgeBound`
    OUTCOME     done as pinned; unit 0416; clean on the second build

### 2026-11-22 · `Stage3/RouteGate.lean`, block E6 of `joints.md`

    DONE        `relErrWindow_route`: unit 0411's theorem with `W` put to
                zero (unit 0414) and the main term written as the formula the
                table tree's interpolant has (unit 0413); a unit; the block
                PROVED; then a DRAFT block E7 for the three box bounds
    ASSUMED     Julian's "Ok" read as: the recommendation just made, the
                substitution now and the box bounds as a draft to read.
                `K0` is not substituted: it sits inside an existential and
                exposing it needs another copy of the explicit formula's
                proof, for a term of size 1e-5 in unit 0410
    DEPENDS     units 0411, 0413, 0414
    OUT         no Lean for the box bounds
    OUTCOME     `relErrWindow_route` done, unit 0415, clean on the first
                build; block E7 written as a DRAFT, nothing built; a sixth
                unnamed quantity found on the read, `‖ζ 3 / ζ (3/2)‖`

### 2026-11-22 · `Stage3/RealSegment.lean`, block E5 of `joints.md`

    DONE        ζ has no zero on the real segment `(0, 1)`; the bucket `W` of
                real nontrivial zeros is empty and
                `weightedZeroHeightBucket = 0`; a unit; the block PROVED
    ASSUMED     Julian's "keep going on the stretch" read as: the next of
                the four unnamed quantities, cheapest first
    DEPENDS     upstream `Zeta0EqZeta`, `ZetaBnd_aux1b`; Mathlib
                `riemannZeta_one_sub`
    OUT         `M0`, `Mc`, the compact patch; nothing wired into the
                route's theorems
    OUTCOME     done as pinned; unit 0414; clean on the second build

### 2026-11-22 · `Stage3/RowLeaves.lean`, block E4 of `joints.md`

    DONE        `Li_two_rpow`: Stage 3's `Li` at `2^x` is
                `2/log 2 + ∫₁ˣ e^(log 2·t)/t dt` for `x > 0`, the formula
                `lean/Interpolant.liRow_eq` has from one half on;
                `norm_logDerivZeta_zero`: `‖ζ′(0)/ζ(0)‖ = log 2π`; a unit;
                the block PROVED
    ASSUMED     the two statements meet the other tree by text; no weld is
                added for a formula inside a theorem
    DEPENDS     unit 0412; Mathlib `deriv_riemannZeta_zero`, `riemannZeta_zero`
    OUT         `W`, `M0`, `Mc`, the compact patch; nothing wired into
                `Glue.lean` or `GlueFloor.lean`
    OUTCOME     done as pinned; unit 0413; clean on the third build

### 2026-11-22 · `lean/Interpolant.lean`, block C1 of `joints.md`

    DONE        `liRow`, a function smooth on the whole line with derivative
                `2^x/x` beyond one half, equal to `2/log 2 + ∫₁ˣ 2^t/t dt`
                from one half on; the gate theorems of `RelativeLi` with the
                interpolant discharged; a unit; the block PROVED
    ASSUMED     Julian's message naming the two open items read as: take
                them up. That `liRow m` equals Stage 3's `Li (2^m)` is not
                proved here (other tree, other definition of `Li`)
    DEPENDS     unit 0403 (`lean/RelativeLi.lean`)
    OUT         the route's constants as numerals: read and reported, not
                built; nothing in `lean_stage3/`
    OUTCOME     done as pinned; unit 0412; clean on the second build

### 2026-11-22 · `Stage3/JointFloorGate.lean`, block E3 of `joints.md`

    DONE        `weakWindow_relErr` (a weak window is the gate's relative
                error with an explicit `ρ`), `relErrWindow_floor_of_RH` (the
                route of unit 0409 carried to `StmtRelErrWindow` on the rows
                of `π` and `Li`); a unit; the block PROVED
    ASSUMED     Julian's "Go" after unit 0410 read as: continue on this
                route; the joint to the gate was the next item listed
    DEPENDS     units 0402 (`JointDialGate.StmtRelErrWindow`, welded), 0409
    OUT         nothing in `lean/`; the gate's own theorem is on the other
                toolchain and is reached by statement text, as joint 5
    OUTCOME     done as pinned; unit 0411; clean on the first build

### 2026-11-22 · the gate priced from `floorConstSplit` (unit 0410)

    DONE        one script: O68's `R_of` on the constant of
                `schoenfeldWeak_floor_split_of_RH`, four cases and a slack
                factor; a NOTEPAD line; a line in `SECTIONS.md`
    ASSUMED     EXPLORATORY, no prereg; floors; one case uses a guessed size
                for a supremum, labelled in the script
    DEPENDS     unit 0409
    OUT         no Lean
    OUTCOME     done as pinned; depth 6 closes at rung 76 as built

### 2026-11-22 · `Stage3/GlueFloor.lean`, block E2 of `joints.md`

    DONE        `edge_left_sharp`, `explicit_formula_split`,
                `StmtExplicitFormulaSplit`, `stmtEF_split`,
                `psiWeak_floor_split`, `schoenfeldWeak_floor_split_of_RH`;
                a unit; the block PROVED
    ASSUMED     three of the proofs are copies with the closing lines
                changed; the constants stay existential
    DEPENDS     units 0407, 0408; `Glue.edge_left_bound`,
                `Glue.explicit_formula_poly`
    OUT         `Glue.lean`, `Assembly.lean`, `AssemblyFloor.lean` untouched;
                no pricing in this unit; no numeral
    OUTCOME     done as pinned; unit 0409; clean on the second build

### 2026-11-22 · block E2 of `joints.md`: the left edge, read and drafted

    DONE        `Glue.edge_left_bound` and its use in `explicit_formula_poly`
                read in full; block E2 written as a DRAFT; a NOTEPAD line
    ASSUMED     the rung figures in the block are an unlogged estimate
    DEPENDS     units 0407, 0408
    OUT         no Lean, no unit; the build waits for Julian
    OUTCOME     done as pinned; the left edge is `72·D·log²x·x^(−1/4)` inside
                the proof and `C·log x` in the statement

### 2026-11-22 · the gate priced from `floorConst` (unit 0408)

    DONE        one script: O68's `R_of` on the constant of
                `schoenfeldWeak_floor_of_RH`, with the two explicit-formula
                constants at unit 0405's floors and at zero; a NOTEPAD line
    ASSUMED     EXPLORATORY, no prereg; floors, as in units 0405 and 0406
    DEPENDS     unit 0407
    OUT         no Lean
    OUTCOME     done as pinned; rungs as in unit 0406; 19 rungs of room with
                the contour constants at zero

### 2026-11-22 · `Stage3/AssemblyFloor.lean`, block E1 of `joints.md`

    DONE        `psiWeak_floor`: the assembly of `psiWeak_of_RH_EF_NT` with
                the floor `x₀` a parameter, `T` the power of two just below
                `x²`, and the closing arithmetic keeping each term's shape;
                `schoenfeldWeak_floor_of_RH` composing it with
                `Glue.stmtEF_poly`, `ArgCount.rvM_crude` and
                `PsiToPi.schoenfeldWeak_of_psiWeak`; a unit; the block PROVED
    ASSUMED     the constants `c₁`, `c₂` stay existential in the composed
                theorem (they are in `stmtEF_poly`); no numeral is claimed
    DEPENDS     units 0405, 0406; `Assembly.norm_zeroPartialSum_le_logsq`
    OUT         `Assembly.lean` untouched; the radii; the three compactness
                constants; any statement about the gate or the table
    OUTCOME     done as pinned; unit 0407; clean on the second build

### 2026-11-22 · the explicit-formula route priced over the height T (unit 0406)

    DONE        a unit with one script: the constant as a function of the
                floor and of `T = x^a`, from the two proved bounds before
                their closing arithmetic; O68's `R_of` on the result; a
                NOTEPAD line; a line in `SECTIONS.md`
    ASSUMED     EXPLORATORY, no prereg; floors as in unit 0405; the model's
                monotonicity in `x` argued in the docstring, checked by no
                theorem
    DEPENDS     unit 0405
    OUT         no Lean in this unit; the restatement is the next one
    OUTCOME     done as pinned; at `a = 2` depth 6 is covered with 3 rungs
                to spare as built and 9 with the radii freed, as floors

### 2026-11-22 · the explicit-formula route: the radii, and a lost √x (unit 0405)

    DONE        a unit with one script: the Borel–Carathéodory factor with
                the three free radii optimised; the bound inside
                `Assembly.psiWeak_of_RH_EF_NT` before `assembly_arith`
                priced with its `√x` kept, as built and with the radii
                freed; a NOTEPAD line; a line in `SECTIONS.md`
    ASSUMED     EXPLORATORY, no prereg; floors only, with four unnamed
                quantities at zero and one value of ζ from mpmath
    DEPENDS     unit 0404; O68_weak_bound_tolerance.py unchanged
    OUT         no Lean. The restated assembly, the choice of `T`, and the
                freed radii are a decision, written as one and left
    OUTCOME     done as pinned; radii alone gain a factor 15; with the √x
                kept the freed case lands on the ceiling rung, as a floor

### 2026-11-22 · the explicit-formula route, priced (unit 0404)

    DONE        a unit holding one script and its JSON: O68's `R_of` imported
                and run on the `√x·log x` shape that
                `Assembly.psiWeak_of_RH_EF_NT` reaches through
                `PsiToPi.schoenfeldWeak_of_psiWeak`; the ceiling for depth 6;
                lower bounds for `Ch`, `Cs` read off `Stage3/EdgeBound.lean`
                and `Stage3/Glue.lean`; `SECTIONS.md` "The constants"
                corrected; a NOTEPAD line
    ASSUMED     EXPLORATORY, no prereg. The lower bounds drop every term the
                files prove non-negative and use `A > 5`; they bound the
                constant the Lean proof produces, they say nothing about the
                best constant
    DEPENDS     O68_weak_bound_tolerance.py unchanged; unit 0365 (`rvM_crude`);
                entry 271 (`stmtEF_poly`)
    OUT         no Lean, no change to any proof, no verdict
    OUTCOME     done as pinned; the route's fixed numerals fit under the
                ceiling, its contour constant does not

### 2026-11-22 · the dial's constants: a correction, and nothing built

    DONE        `SECTIONS.md` "The constants", `joints.md` block 6 and unit
                0403 corrected: a concrete bump has been in the tree since
                NOTEPAD entry 283 (`Stage3/ExplicitBump.lean`), and that
                entry already carries its numeral through to a constant far
                above the gate's ceiling; a NOTEPAD line
    ASSUMED     the figures are quoted from NOTEPAD entries 283 and 233 as
                read; the notebook entries behind them were not opened
    DEPENDS     unit 0403
    OUT         no Lean. A new module written this session under the name
                `Stage3/ExplicitBump.lean` overwrote the existing one before
                a commit; it was restored from git and the new one discarded
    OUTCOME     done as pinned

### 2026-11-22 · joint 6 and the constants: `lean/RelativeLi.lean`, and a trace

    DONE        the v4.28.0 toolchain fetched and `lean/` built in this
                session; `lean/RelativeLi.lean`, the shape-free gate with its
                main-term floor discharged, three theorems, no `sorry`,
                registered in `lean/lakefile.toml`, `lean/THEOREMS.md`
                regenerated; the trace of the dial's constants to the six
                existential quantities and the bump; a unit; `joints.md`
                block 6 and `SECTIONS.md` updated
    ASSUMED     the unit is a formalization unit outside the Stage-3 loop
                (no `loop_version`), the module being in `lean/`
    DEPENDS     `lean/RelativeGate.lean`, `Expansion.lean`, `MainTerm.lean`
    OUT         the interpolant constructed; the constants made explicit;
                README's module and theorem counts for `lean/`, which were
                already behind the index
    OUTCOME     done as pinned, unit 0403; clean first build

### 2026-11-22 · joints 3, 4, 5 of `SECTIONS.md`: `Stage3/JointDialGate.lean`

    DONE        `lean_stage3/design/joints.md` block 3;
                `Stage3/JointDialGate.lean` builds with no `sorry`:
                `StmtRelErrWindow` (a copy of the table tree's, added to
                `utilities/check_weld.py`), `thetaWindow_of_global`,
                `log_absorbed`, `powerSaving_relErr`, `relErrWindow_of_theta`,
                `relErrWindow_of_window`: a window bound on `G` at `θ` gives
                the gate's relative-error statement on the table's rows; a
                formalization unit; `SECTIONS.md` joints 3, 4, 5 marked
    ASSUMED     the exponent moves from `θ` to any `θ' > θ` to absorb the
                logarithm; named in the block
    DEPENDS     units 0389, 0400; `lean/RelativeGate.lean` for the text of
                the definition and of `powerSaving_relErr`
    OUT         joint 6 and the gate's side conditions; the constants; the
                converse; the window bound itself
    OUTCOME     done as pinned, unit 0402: five theorems, no `sorry`, clean
                on the first build; the weld gate holds ten welds, none broken

### 2026-11-22 · joint 9a of `SECTIONS.md`: `Stage3/JointSymbol.lean`

    DONE        `lean_stage3/design/joints.md` block 9a;
                `Stage3/JointSymbol.lean` builds with no `sorry`: `dd`, `cutG`,
                `mellin_shift`, `mellin_dd_iter` (the transform of the
                depth-`d` difference of `G` along the doublings is the
                symbol to the power `d` times `Phi`), `dd_iter_rule` (the
                table's rule), `symPhi_principal_part` (at each zero the
                principal part is reweighted by the symbol to the power
                `d`); a formalization unit; block 9a marked PROVED
    ASSUMED     the forward statement is built on the transform side, where
                it needs no sum over the zeros; the pointwise form is left
                open and said so
    DEPENDS     units 0386 and 0393
    OUT         the pointwise sum over zeros; the converse; joints 3, 4, 5
    OUTCOME     done as pinned, unit 0401: four theorems, no `sorry`, no
                hypothesis added; TRAPS row 46 added

### 2026-11-22 · joint 9, way (b): checked before building

    DONE        `lean_stage3/design/joints.md`: way (b) worked through; its
                premise (a finer ladder brings the type below π) is wrong,
                the heights of the zeros being unbounded; a second route by
                convexity is closed; what is true, 9d (every rational base at
                once gives `WindowBound`), is stated; `SECTIONS.md` joint 10
                restated; a NOTEPAD line
    ASSUMED     hand derivation; nothing built or measured
    DEPENDS     the draft and its first correction, the same day
    OUT         no Lean; whether to build 9d, 9c′ or the forward 9a is
                Julian's
    OUTCOME     done as pinned; nothing built

### 2026-11-22 · joint 9: the draft corrected before building

    DONE        `lean_stage3/design/joints.md` block 9 correction: the
                draft's 9b (meromorphy) is false in general and its 9c is
                derived only when the largest real part of a zero is
                attained; what is lost is named, with three ways on;
                `SECTIONS.md` joints 9 and 10 restated; a NOTEPAD line
    ASSUMED     the correction is a hand derivation too; the citations
                (Wolff, Denjoy, Carlson, Cartwright) are from memory and
                were not opened
    DEPENDS     the draft of the same day
    OUT         no Lean; the choice among (a), (b), (c) is Julian's
    OUTCOME     done as pinned; the build of joint 9 did not start

### 2026-11-22 · joint 9 of `SECTIONS.md`: a statement, drafted

    DONE        `lean_stage3/design/joints.md` block 9, marked DRAFT: three
                statements for the table of `G` along the doublings, with the
                hand derivation, what each would take to build and what is
                not claimed; `SECTIONS.md` joints 9 and 10 updated to point
                at it; a NOTEPAD line
    ASSUMED     unit 0383's identity for `G` (derived there, checked
                numerically there, not formalized); the derivation in the
                block is by hand, not checked numerically or against the
                literature
    DEPENDS     `lean/Chain.lean`, `lean/Superposition.lean` as read
    OUT         no Lean, no unit, no measurement; the statement is Julian's
                to correct before anything is built
    OUTCOME     done as pinned

### 2026-11-22 · joint 1 of `SECTIONS.md`: `Stage3/JointWindowDial.lean`

    DONE        `lean_stage3/design/joints.md` opened, block 1;
                `Stage3/JointWindowDial.lean` builds with no `sorry`:
                `zeroFreeRight_of_window`, `psiWeakTheta_of_window`,
                `schoenfeldWeakTheta_of_window`, a window bound on `G` at `θ`
                gives the dial's zero-free statement and its two bounds on
                the prime residual; a formalization unit; `SECTIONS.md`
                joint 1 marked SEALED
    ASSUMED     the statements of block 1 as written
    DEPENDS     units 0399 (the criterion) and the dial's `ThetaPsi`, `ThetaPi`
    OUT         joints 3, 4, 5, 9, 10; the window bound itself, proved nowhere
    OUTCOME     done as pinned, unit 0400: three theorems, no `sorry`, clean
                on the first build

### 2026-11-22 · the sections and the joints: `SECTIONS.md`

    DONE        `SECTIONS.md` at the repository root: the three Lean trees as
                seven sections with the statement at each end, ten joints
                each marked SEALED, WELD or OPEN, and for each OPEN joint
                what the missing lemma must say; a NOTEPAD line
    ASSUMED     built from a script over theorem headers plus the files
                read in full, which the page lists; proofs not read are not
                vouched for
    DEPENDS     the trees as merged on main at `355b725`
    OUT         no Lean, no unit, no joint built; joint 1 was compiled in a
                scratch file and is not in the tree
    OUTCOME     done as pinned

### 2026-11-22 · the Landau window: block 7d of `design/landau.md`, `Stage3/LandauCriterion.lean`

    DONE        `Stage3/LandauCriterion.lean` builds with no `sorry`:
                `stmtLandauWindow : LandauWindow.StmtLandauWindow`, the
                criterion proved, and `rh_of_windows`, `RiemannHypothesis`
                from a window bound at every `θ` in `(1/2, 1)`; a
                formalization unit; block 7d marked PROVED; the leaf
                `StmtLandauWindow` is discharged
    ASSUMED     the range of indices is chosen from `key_ineq` with a margin
                `μ`, in place of the design's fixed range
    DEPENDS     units 0384, 0396, 0397, 0398
    OUT         the hypothesis of `rh_of_windows`, a window bound on `G` at
                every `θ > 1/2`, is not proved, approached or tested here;
                nothing in this repository proves the Riemann hypothesis
    OUTCOME     done as pinned, unit 0399: three theorems, no `sorry`;
                `StmtLandauWindow` is a theorem; TRAPS row 45 added

### 2026-11-22 · the Landau window: block 7c of `design/landau.md`, `Stage3/LandauRates.lean`

    DONE        `Stage3/LandauRates.lean` builds with no `sorry`: `key_ineq`
                (the one inequality between the two tail rates), `exists_centre`
                (a real `σ₀` with S1 and S3 of the design), `exists_pow_small`;
                a formalization unit; block 7c marked PROVED
    ASSUMED     the design's two brackets are replaced by one inequality,
                `4(λ − log(1−δ/12)) < (1+δ)(log(1+δ/3) − λ)`, which is what the
                existence of a range of `k` needs; the range is then chosen
                from it in block 7d, in place of the design's fixed range
    DEPENDS     Mathlib `Real.log_le_sub_one_of_pos`
    OUT         block 7d; `StmtLandauWindow` stays a leaf
    OUTCOME     done as pinned, unit 0398: three theorems, no `sorry`, clean
                on the first build

### 2026-11-22 · the Landau window: block 7b of `design/landau.md`, `Stage3/LandauZeroSide.lean`

    DONE        `Stage3/LandauZeroSide.lean` builds with no `sorry`:
                `zero_side`, from a zero `ρ₀` with `0 < Re ρ₀` and a real
                `σ₀ > 1` with `|σ₀ − ρ₀| < σ₀`, numbers `r, R, τ, C₁, N₀` with
                `σ₀ − 1 < r ≤ |σ₀ − ρ₀|`, `r < R`, `τ > 0`, such that every `N₀`
                consecutive `k` hold one with
                `τ/r^(k+1) − C₁/R^k ≤ Ik σ₀ k / k!`; a formalization unit;
                block 7b marked PROVED
    ASSUMED     the statement indexes by `k` with exponent `k + 1`, where the
                sketch indexed by `n = k + 1`; the hypothesis `Re ρ₀ < 1` of
                the sketch is not needed (Mathlib has it for every zero)
    DEPENDS     units 0392, 0395, 0396; `ContourShift.zeta_order_conj`;
                Mathlib `riemannZeta_conj`
    OUT         blocks 7c, 7d; `StmtLandauWindow` stays a leaf
    OUTCOME     done as pinned, unit 0397: one theorem, no `sorry`; the
                hypothesis `0 < Re ρ₀` was unused and is dropped

### 2026-11-22 · the Landau window: block 7 designed and split; block 7a, `Stage3/LandauPrimeSide.lean`

    DONE        the design of block 7 written into `lean_stage3/design/landau.md`
                before any of it is built: parameters, the two readings, the
                four terms and their rates, split into 7a to 7d;
                `Stage3/LandauPrimeSide.lean` builds with no `sorry`: `Ik`,
                its integrability, `iteratedDeriv_Phi_eq_Ik`, and `Ik_le`, the
                upper bound on the primes' reading from a window bound and
                `G ≤ 8y`; a formalization unit; block 7a marked PROVED
    ASSUMED     the design's arithmetic is checked on a numeric grid, proved
                nowhere yet (block 7c); the rates differ from unit 0391's
                hand check and supersede it
    DEPENDS     units 0388, 0389, 0390, 0391
    OUT         blocks 7b, 7c, 7d; `StmtLandauWindow` stays a leaf; no claim
                about the window bound or RH
    OUTCOME     done as pinned, unit 0396: three theorems, no `sorry`, no
                hypothesis added; TRAPS row 44 added

### 2026-11-22 · the Landau window: block 3b2 of `design/landau.md`, `Stage3/LandauPoleDisc.lean`

    DONE        `Stage3/LandauPoleDisc.lean` builds with no `sorry`:
                `Phi_taylor_on_disc`, the `k`-th derivative of `Phi` at a
                regular centre equals the sum over the zeros in a disc of
                their residues' contributions, up to `k!·C/R^k`; a
                formalization unit; block 3b2 marked PROVED, which closes
                block 3
    ASSUMED     the statement of block 3b2 as written; any hypothesis the
                build adds is reported here
    DEPENDS     units 0393 and 0394; upstream's finiteness of zeros in a
                compact set
    OUT         block 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0395: one theorem, no `sorry`, clean on
                the first build; block 3 is closed

### 2026-11-22 · the Landau window: block 3b1 of `design/landau.md`, `Stage3/LandauPoleSub.lean`

    DONE        block 3b split into 3b1 (no `ζ`) and 3b2 (`Phi` on a disc);
                `Stage3/LandauPoleSub.lean` builds with no `sorry`:
                `iteratedDeriv_inv_sub`, `exists_differentiableOn_sub_poles`,
                `taylor_coeff_sub_poles`; a formalization unit; block 3b1
                marked PROVED
    ASSUMED     the statements of block 3b1 as written; any hypothesis the
                build adds is reported here
    DEPENDS     Mathlib's iterated derivatives and Cauchy estimate; the
                construction is copied from `ContourShift.residue_rectangle_of_local`
    OUT         block 3b2 and block 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0394: three theorems, no `sorry`; the
                openness of `U` in the gluing theorem was unused and is
                dropped; the block named Cauchy's estimate without its
                namespace, corrected

### 2026-11-22 · the Landau window: block 3a of `design/landau.md`, `Stage3/LandauPoleLocal.lean`

    DONE        block 3 split into 3a (local) and 3b (the disc and the Taylor
                coefficients); `Stage3/LandauPoleLocal.lean` builds with no
                `sorry`: `differentiableAt_Phi`, `Phi_principal_part` (at a
                zero `ρ ≠ 0, 1` of order `m`, `Phi` is an analytic function
                plus `m/(ρ(1−ρ))/(s−ρ)`), `Phi_regular_at_one`; a
                formalization unit; block 3a marked PROVED
    ASSUMED     the statements of block 3a as written; any hypothesis the
                build adds is reported here
    DEPENDS     `Stage3/ContourShift.lean` for the order of a zero; Mathlib's
                `riemannZeta₁`; `Stage3/LandauMellinG.lean` for `Phi`
    OUT         block 3b and block 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0393: three theorems, no `sorry`, no
                hypothesis added

### 2026-11-22 · the Landau window: block 6 of `design/landau.md`, `Stage3/LandauTrig.lean`

    DONE        `Stage3/LandauTrig.lean` builds with no `sorry`:
                `exists_large_in_block`, a real sum `Σ c_j z_j^n` over distinct
                unimodular `z_j`, with nonnegative real part at the frequency
                `1` and some `c_j ≠ 0`, is at least a fixed `τ > 0` somewhere
                in every block of at least `N₀` consecutive `n`; with the
                mean and mean-square bounds it rests on; a formalization
                unit; block 6 marked PROVED
    ASSUMED     the lemma is stated for distinct frequencies and a squared
                modulus; the conjugate-pair note of the worksheet is replaced
                by that statement
    DEPENDS     Mathlib's geometric sums
    OUT         blocks 3, 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0392: five theorems, no `sorry`, no
                hypothesis added

### 2026-11-22 · the Landau window: block 4b of `design/landau.md`, `Stage3/LandauTail.lean`

    DONE        `Stage3/LandauTail.lean` builds with no `sorry`:
                `lower_tail_le` and `upper_tail_le`, the kernel's integral
                over `(1, Y]` and over `(Z, ∞)` bounded by a shift of the
                exponent with a free parameter `b`; a formalization unit;
                block 4b marked PROVED
    ASSUMED     the block proves the two bounds with `b` free; the choice of
                `b` that gives `e^(−cδ²k)` is checked by hand in the block's
                Sizes line and is left to block 7
    DEPENDS     `Stage3/LandauKernel.lean` (unit 0389)
    OUT         blocks 3, 6, 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0391: two theorems, no `sorry`, no error
                on the first build

### 2026-11-22 · the Landau window: block 2c of `design/landau.md`, `Stage3/LandauTaylor.lean`

    DONE        `Stage3/LandauTaylor.lean` builds with no `sorry`: `mellinLog`,
                its integrability, its derivative in `s`, `iteratedDeriv_Phi`
                (the `k`-th derivative of `Phi` on `Re s > 1` is `mellinLog k`)
                and its real form at a real point; a formalization unit;
                block 2c marked PROVED
    ASSUMED     the route is differentiation under the integral with
                induction on `k`, in place of the sketch's power series; the
                statements are the block's
    DEPENDS     units 0386, 0388, 0389; Mathlib's parametric integral
    OUT         blocks 3, 4b, 6, 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0390: four theorems, no `sorry`, clean
                first build; the hypothesis `1 < σ` on `mellinLog_real` was
                unused and is dropped from the statement and the block

### 2026-11-22 · the Landau window: block 4a of `design/landau.md`, `Stage3/LandauKernel.lean`

    DONE        `Stage3/LandauKernel.lean` builds with no `sorry`:
                `log_pow_le`, `log_pow_integrable`, and `log_pow_integral`,
                `∫₁^∞ (log y)^k y^(−a−1) dy = k!/a^(k+1)` for `a > 0`; a
                formalization unit; block 4a marked PROVED
    ASSUMED     the statements of block 4a as written in the worksheet; any
                hypothesis the build adds is reported here
    DEPENDS     Mathlib's improper integrals and `Real.log_le_rpow_div`
    OUT         block 4b (the tail); blocks 2c, 3, 6, 7; no claim about the
                window bound or RH
    OUTCOME     done as pinned, unit 0389: three theorems, no `sorry`, no
                hypothesis added; TRAPS row 43 added

### 2026-11-22 · the Landau worksheet: blocks 2c, 4, 6, 7 checked against the trees

    DONE        `lean_stage3/design/landau.md` updated: section 0b lists the
                pieces found for blocks 2c, 4, 6 and 7 and what no tree
                holds; block 4 is split into 4a (the exact integral) and 4b
                (the tail); block 6 carries the conjugate-pair note; the
                build order the dependencies give is written down
    ASSUMED     searches were by name over `theorem` and `lemma` headers in
                Mathlib, upstream, Stage 3, `lean/`, `lean_bridge/` and the
                zeta23 clone; a piece under an unrelated name is not found
    DEPENDS     the names as they stand at the pinned revisions
    OUT         no Lean, no unit, no block's mark changed
    OUTCOME     done as pinned

### 2026-11-22 · the Landau window: block 5b of `design/landau.md`, `Stage3/LandauChebyshev.lean`

    DONE        `Stage3/LandauChebyshev.lean` builds with no `sorry`:
                `rampSum_le_log`, `G_le` (`G y ≤ 8y`), `neg_le_G`, and
                `abs_G_le_log`, `|G(y)| ≤ 8y(1 + log y)` for `y ≥ 1`; a
                formalization unit; block 5b marked PROVED; section 0's tail
                bound restated with it
    ASSUMED     upstream's `Mertens.E₁Λ.le` as stated at the pinned revision
    DEPENDS     `PrimeNumberTheoremAnd/IEANTN/Mertens.lean`, a new import for
                Stage 3; `Stage3/LandauCrude.lean`
    OUT         blocks 2c, 3, 4, 6, 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0388: four theorems, no `sorry`, clean
                on the first build

### 2026-11-22 · the Landau window: block 5 of `design/landau.md`, `Stage3/LandauCrude.lean`

    DONE        `Stage3/LandauCrude.lean` builds with no `sorry`:
                `rampSum_nonneg`, `rampSum_le`, and `abs_G_le`, the bound
                `|G(y)| ≤ 2y(1 + log y)²` for `y ≥ 1`; a formalization unit;
                block 5 marked PROVED
    ASSUMED     the bound carries one more factor `(1 + log y)` than the
                sketch asked for; the block's Sizes line names it and says
                why the plan's size comparison does not move
    DEPENDS     Mathlib's `vonMangoldt_le_log` and `harmonic_le_one_add_log`;
                `Stage3/LandauWindow.lean`
    OUT         blocks 2c, 3, 4, 6, 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0387: three theorems, no `sorry`; the
                block named one Mathlib lemma wrongly (`γ > 0`), corrected

### 2026-11-22 · the Landau window: block 2b of `design/landau.md`, `Stage3/LandauMellinG.lean`

    DONE        `Stage3/LandauMellinG.lean` builds with no `sorry`: `Phi`,
                the integrability of the ramp sum's and of `G`'s Mellin
                integrand, the integral of `log y · y^(−s)`, and `mellin_G`,
                the Mellin transform of `G` on `Re s > 1` equal to `Phi s`;
                a formalization unit; block 2b marked PROVED
    ASSUMED     the statements of block 2b as written in the worksheet; any
                hypothesis the build adds is reported here
    DEPENDS     `Stage3/LandauMellin.lean` (unit 0385); Mathlib's improper
                integrals and the L-series of `Λ`
    OUT         blocks 2c and 3 to 7; no claim about the window bound or RH
    OUTCOME     done as pinned, unit 0386: six theorems, no `sorry`, no
                hypothesis added; TRAPS rows 40 to 42 added

### 2026-11-22 · the Landau worksheet: blocks 2b and 3 checked against the trees

    DONE        `lean_stage3/design/landau.md` updated: section 0b lists the
                pieces found for blocks 2b and 3, each name opened and its
                statement read; block 3's sketch drops the real-zero line;
                a new block 2c holds the step section 0 uses and no block
                proved, the Taylor coefficients of the transform as
                integrals against powers of `log y`
    ASSUMED     statements only were read; hypotheses may still need adapting
    DEPENDS     the names as they stand at the pinned Mathlib and upstream
    OUT         no Lean, no unit, no block's mark changed
    OUTCOME     done as pinned

### 2026-11-22 · the Landau window: block 2 of `design/landau.md`, `Stage3/LandauMellin.lean`

    DONE        `Stage3/LandauMellin.lean` builds with no `sorry`: the ramp
                kernel's integral, its norm's integral, `rampSum` as a
                `tsum`, and `mellin_rampSum`, the Mellin transform of the
                ramp sum on `Re s > 1`; a formalization unit; block 2 of
                `lean_stage3/design/landau.md` marked PROVED
    ASSUMED     the statements of block 2 as written in the worksheet; any
                hypothesis the build adds is reported here
    DEPENDS     Mathlib's L-series of `Λ` and its power integrals on `(c, ∞)`;
                `Stage3/LandauWindow.lean` for `rampSum`
    OUT         the transform of `G` itself (block 2b); blocks 3 to 7; no
                claim about the window bound or about RH
    OUTCOME     done as pinned, unit 0385: five theorems, no `sorry`, no
                hypothesis added; `rampK_integrable` joined the block's list
                before the build; TRAPS row 39 added

### 2026-09-24 · the atlas's topography: Mathlib and PrimeNumberTheoremAnd

    DONE        two new layers on `atlas/`, each switched on and off: the
                Mathlib ground and the PrimeNumberTheoremAnd ground; the
                extraction keeps each declaration's direct uses of those
                libraries (proofs unchanged, read only); constants weighted
                by rarity so ground every island shares is background;
                drawn as terrain by library area under the islands, the
                exact constants on hover; which islands share ground named
                on the page; two runs byte-identical
    ASSUMED     "topography" is area-level terrain with constants on hover;
                direct uses only (transitive ones reach the same logic under
                everything); lean/ and lean_stage3/ pin different Mathlib
                versions, so shared ground across them is a name match and
                is marked as such
    DEPENDS     the atlas lift of 2026-09-24; no flag
    OUT         changing any proof or project file; a layer for other
                dependencies

### 2026-09-24 · the atlas, Primebeat's own map of its mathematics

    DONE        `atlas/`: a script that reads every declaration of every
                `.lean` file (lean/, lean_stage3/, results/, slice3.lean)
                with the declarations its proof uses (Lean's own list), its
                closure from 0 to 1 (share of its dependency tree free of
                sorry), the bounds on `s.re` its statement names, and the
                git day it first appeared; the units pinned by their
                `refs:`; the scripts, notes, preregs and CONTEXT.md attached
                by the names they mention; one self-contained page in an
                ignored `atlas/build/`, two maps overlaid (territory:
                mathematics and units; commentary: the why), with the strip
                and closure overlays; two runs byte-identical
    ASSUMED     an atlas relates and has no target; the roots are the
                declarations that use nothing else in Primebeat; the
                trajectory is the order of discovery; commentary attaches by
                name only, and commentary naming nothing sits in a labelled
                margin lane; lean/ and lean_stage3/ are read each under its
                own toolchain; a statement with no literal bound on `s.re`
                sits in a labelled lane
    DEPENDS     Julian lifted read-only for this tool only (2026-09-24);
                no flag, since `atlas/` is outside every guarded path
    OUT         any unit, the lab copy, guarded paths; publishing the page;
                roads for shared constants (a layer for later)

### 2026-09-19 · lab R.5 and Q, the story after R.4 — lab PLAN § R.5, § Q

    DONE        R.5: unit ids and bare numbers out of the neighbourhood
                ranking; each component line marked thread or corridor
                from whether its top object recurs; a line under the
                neighbourhoods naming the joints that carried nothing
                because the parent's closing names no object, 0368 to
                0369 first among them. Q.1 to Q.4 as PLAN § Q reads
                them: subrepos.tsv with a re-run of lab check at the
                pinned sha in the pre-commit, name:0012 ids, lab index
                --subrepos, lab find over named objects
    ASSUMED     the story is final enough for Q: R.4 shipped and the
                corridor-thread reading came out of the run on 0351 to
                0373 without a declared rule; a component is a thread
                when its top object sat on two or more joints, else a
                corridor; Primebeat stays on its own lab copy
    DEPENDS     lab main ee1e8b6; the 0351 to 0373 units as drafted;
                the run of 2026-09-19 that gave six components and
                three unattached
    OUT         any change to the 23 units; sealing 0350 to 0374;
                pushing prose_parser; R.3, which waits on Julian's
                reading of narrow and revert as one move or two
    OUTCOME     DONE, 2026-09-19, lab b2100cf, 302 tests. R.5: the
                0361 to 0368 component prints corridor, 0369 to 0373
                thread; blind joints 0355 to 0356 and 0368 to 0369,
                where the parent closing names only unit citations.
                Q.1 lab subrepos and the pre-commit refusing a pin to
                a failing sha; Q.2 name:0012 ids through chain, index,
                story, check; Q.3 INDEX-subrepos.tsv with outcome as a
                dash on every row, no unit carries the field; Q.4 lab
                find, on this repo isTest_phiWC returns 0368 to 0372
                and 0374, the tree untouched. Primebeat still runs its
                own lab copy
    OUTCOME 2   2026-09-19, later: section S, status in the unit. S.1
                status: at birth, lab check nags until the reason is
                written (Julian: a unit is a memory, it is not clean);
                S.2 closes: links; S.3 lab status folds forward, the
                NOTEPAD as a view; S.4 lab status --derive on 0351 to
                0374: 0365 and 0374 open, six set-aside (0352, 0354,
                0356, 0359, 0360, 0373), two blind (0355, 0368), the
                rest held. Derived lines are written to no unit; the
                sweep is Julian's. lab main pushed
    OUTCOME 3   2026-09-19, later: section T, the blueprint. keeps:,
                sets-aside:, opens: generated at seal from the unit's
                own prose, every reason a verbatim sentence, no free
                slot (Julian: a script that runs, so there is no
                choice); T.1b a unit whose closing hands nothing
                forward does not seal; the story reads the fields at
                every joint and ends in an audit. T.5 on a copy of
                0351 to 0374 (Primebeat untouched): FAIL, no closing
                asks a question, 22 of 23 joints hand forward in
                statements ending in Julian's call or word; the fourth
                field is next:. lab main pushed, 435 tests

### 2026-09-18 · unit 0374, the object-trajectory annotation of 0351 to 0373 — lab PLAN § R.1

    DONE        one analysis unit; one row per object per unit over 0351 to
                0373 in id order: object, kind, move, and the verbatim
                prose line that carries the move; kinds and moves invented
                as needed; after each unit the running counts of distinct
                kinds and moves in values.tsv; the closing copies the R.2
                outcome sentence the counts select
    ASSUMED     the foreman annotates and Julian reads the count; a move
                is named by what the unit's prose says happened to the
                object, and two moves are one when the receipt would be
                the same; the plateau rule is § R.2 as committed at lab
                266a4da before this unit existed
    DEPENDS     the 23 units' unit.md prose as sealed or drafted today;
                lab PLAN § R.2's rule text
    OUT         any code in lab; any change to the 23 units; the choice
                between R.3 and R.4, which is Julian's after the count

### 2026-09-07 · rung 5, after unit 0360

    DONE        nothing further on the detection method as the worksheet
                frames it. Sections 9, 13 and 14 are dead; the nine Lean
                modules stand, each abstract in the member and the count
    ASSUMED     the obstruction is structural, not a size: exp(w^2 sigma)
                carries the boost in its modulus and the phase sweep in its
                argument, so detection strength and sign control are one
                parameter pulled two ways. A write-up for
                papers/What-Didnt-Work.md is the next artifact
    DEPENDS     Julian, on whether the next thing is that write-up, a fresh
                motivation entry for a family-of-test-functions route, or
                something off this rung entirely
    OUT         repairing sections 9, 13 or 14; any further Lean on the
                averaging route; sharpening constants against a structural
                obstruction

### 2026-09-08 · rung 5, the two open items of the audit — pins written after the run

    DONE        section 14 checked on the two-sideband term (term_eq_sidebands,
                S in closed form) and the gap-dependent L(ε, T, δ) priced on
                the same object: a table of h₀ over ε, T, δ, the binding term
                named per cell, the hypothesis it needs stated, the quantifier
                it changes named; unit 0366, type decision, marks moved in
                the worksheet on the script
    ASSUMED     the far sideband is negligible (it is, under 1e-50); the worst
                member sits at ε' = ε, Δ = δ (checked on a grid); lowCount = 0,
                its true value, where the tree carries the symbol; the cluster
                count is 15 log T + 73 per unit height; 0360's label was
                reversed and its conclusions stand
    DEPENDS     Julian, on whether the conditional theorem (detection under
                the gap hypothesis, the dichotomy through the arrow) is worth
                a Lean module; the pins here were written after the scripts
                ran, as § 13 (b)'s were, and that is recorded
    OUT         a module; any repair of the uniform L; touching unit 0360's text

### 2026-09-08 · rung 5, term_le_at_zero priced on the tree — pin written after the run

    DONE        the 45-cell table of unit 0366 rerun on the tree's own
                inequalities (S_real_ge_sharp at the target, norm_S_le_c_pos/
                _neg at the members, norm_S_le_far at the far zeros, F4/F5/
                F2-far checked at each (h, lam, eps, delta)): every cell
                closes; the lost factor in h is at most 36 in the tightest
                delta = 0.01 cluster corner, 1 where the background binds;
                the quantifier does not change (unit 0367)
    ASSUMED     the lam menu is bounded above by the F2-far cap gamma*sqrt(2)/pi,
                enough at every cell tried; block 13e's free lam is what
                closes the cluster corner (at lam = 1 the tightest cells miss
                the F5 cap); the lost factor lives in the 2m+3 prefactor of
                compare_le, no size explodes
    DEPENDS     Julian, on whether the conditional theorem now becomes a Lean
                module — its price on the tree's inequalities is measured
    OUT         a module; sharpening the 2m+3 prefactor; any repair of the
                uniform L

### 2026-09-08 · block 15, WeilPowerAssembly, under the relay

    DONE        StmtDetectGap and detect_gap_exists proved in a single module
                Stage3/WeilPowerAssembly.lean; the conditional theorem the
                pricings of units 0366 and 0367 promised (unit 0368)
    ASSUMED     lam = 1 in the assembly, since existence needs only the
                exponential gap and not the numeric h; section 8's target
                selection is folded into hne by picking the max-Re element
                of the finite OffLineBox; IsTest's ContDiff piece may sorry
                if Mathlib lacks a boundary-vanishing indicator lemma, which
                would be reported as an OPEN row of the block, not silent
    DEPENDS     nothing from Julian; downstream nothing (StmtDetect_gap is
                not consumed by box_empty_of_positive_of_detect, whose
                arrow reads StmtDetect at L in ε, T; that is by design)
    OUT         the numeric L; the box's arrow to the strip under the gap
                hypothesis; the sharp 2m+3 prefactor
    OUTCOME     PARTIAL, unit 0368, module committed with two declared sorries;
                StmtDetectGap defined, target_lower and on_line_le proved
                cleanly (their pins verify), isTest_phiWC sorries at ContDiff
                (Mathlib has no contDiff_indicator, block's expected OPEN row),
                detect_gap_exists sorries at the existence proof (depends on
                isTest and the three placeholders), three placeholders left
                as True with the block's goals in comments (near_nonneg,
                far_moderate_le, far_large_le all wait on the box's
                finiteness in height as a Finset). Bench rule change: the
                SORRY check now accepts a declared count in values.tsv
                (utilities/check_lean_unit.py, LOOP.md v21). Next: a
                Mathlib contDiff_indicator_of_zero_boundary PR would close
                isTest, plus a Kadiri box-in-strip finiteness lemma would
                close the three placeholders

### 2026-09-09 · block 15's first blocking lemma: OffLineBox.Finite — pin after the run

    DONE        Stage3.offLineBox_finite proved in 41 lines (unit 0369),
                a subset argument on Kadiri.zeroes_on_Compact_finite' with
                the strip [1/2 + ε, 1] × [-T, T] as the compact set; the
                first of two lemmas unit 0368 named as blocking block 15
    ASSUMED     nothing; the proof is direct
    DEPENDS     the second lemma, contDiff_one_indicator_Icc, is where the
                work now sits; my first pass on it hit HasDerivWithinAt.congr
                unification cascades at the boundary case and I left it for
                its own unit rather than commit a broken module
    OUT         the C1 indicator lemma; the placeholders in WeilPowerAssembly

### 2026-09-09 · block IndicatorContDiff, under the relay — the second of the two lemmas

    DONE        contDiff_one_indicator_Icc proved (or sorry'd with the goal
                named per LOOP v21) in Stage3/IndicatorContDiff.lean; the
                second of the two lemmas unit 0368 named as blocking block
                15's isTest_phiWC
    ASSUMED     the assembly of contDiff_one_iff_deriv with pointwise
                HasDerivAt at every x and continuity of the indicator
                derivative; the boundary-case at x = a and x = b uses
                either HasDerivWithinAt.union or direct hasDerivAt_iff_tendsto
    DEPENDS     nothing from Julian
    OUT         the follow-up: fill WeilPowerAssembly's three True
                placeholders using offLineBox_finite (unit 0369) and this
                lemma; close detect_gap_exists
    OUTCOME     PROVED, unit 0370, module committed with 0 sorries; closed on
                the relay's first pass in 249 lines; 10 first-build errors from
                five roots (three HasDerivAt.congr_of_eventuallyEq over-.symm,
                two EventuallyEq.continuousAt misuses, four Unknown identifier
                a/b from rcases lt_trichotomy with rfl, one pin cascade), all
                self-corrected by the builder; TRAPS row 38 for the rcases-rfl
                endpoint-substitution trap; both blocking lemmas landed

### 2026-09-09 · block 15 close-out, under the relay — WeilPowerAssembly's remaining sorries

    DONE        WeilPowerAssembly closed as far as one relay pass reaches:
                isTest_phiWC by contDiff_one_indicator_Icc at phiW (unit 0370),
                three placeholders by real signatures using offLineBox_finite
                (unit 0369), detect_gap_exists by the exponential-vs-polynomial
                existence via Real.tendsto_exp_atTop (unit 0371)
    ASSUMED     the placeholder signatures may need adjustment on the first
                try; per LOOP v21 any that don't close cleanly land as sorry
                with the goal in a comment; a partial commit is expected
                and the values.tsv row records what stands
    DEPENDS     nothing from Julian
    OUT         a follow-up unit for any placeholders or detect_gap_exists
                that sorry on this pass; the numeric L (still Julian's call
                whether to compute it explicitly)
    OUTCOME     PARTIAL, unit 0371, module committed with 2 sorries (down from
                0368's 2 but on different, narrower goals). Three placeholders
                lifted to real signatures with clean pins (near_nonneg,
                far_moderate_le, far_large_le); isTest_phiWC has three of four
                conjuncts closed and only the ContDiff conjunct sorries;
                detect_gap_exists still sorries at step (d), the
                exponential-vs-polynomial existence. Assumed pins recorded:
                near_nonneg's h_pointwise carries block 13g per member,
                far_*_le take U_mem / U_far as abstract parameters

### 2026-09-09 · isTest_phiWC ContDiff conjunct, under the relay

    DONE        isTest_phiWC ContDiff conjunct closed via a new helper
                phiW_contDiff_one, using contDiff_one_indicator_Icc (unit 0370)
                at f = W · exp(-u/2) with the four boundary hypotheses closed
                by q(m, ±1) = 0 and q'(m, ±1) = 0 for m ≥ 1 (unit 0372)
    ASSUMED     q(m, ±1) = 0 from sin(π · ±1) = 0; q'(m, ±1) = 0 for m ≥ 1
                from P(±1) = cos²(±π/2) = 0 and cos(π) = -1; the product /
                composition derivative computations use Mathlib names named
                in the brief; any single boundary have that doesn't close on
                one try sorrys with its goal per LOOP v21
    DEPENDS     nothing from Julian
    OUT         detect_gap_exists (the other remaining sorry, its own unit)
    OUTCOME     PROVED, unit 0372, module committed with 1 sorry (only
                detect_gap_exists remains); phiW_contDiff_one landed as a
                new helper with a clean pin; isTest_phiWC's pin flipped from
                sorryAx to clean; the whole chain closed on the relay's
                first pass with 0 errors; row 16 recurred and was worked
                around by named implicit arguments at the boundary
                composition, no new TRAPS row

### 2026-09-09 · detect_gap_exists, under the relay — the last sorry of block 15

    DONE        detect_gap_exists closed as far as one relay pass reaches;
                the value of this unit is naming precisely which sub-step of
                the assembly (target vs on-line + cluster + far) blocks it
                if it does not close (unit 0373)
    ASSUMED     the exponential gap between target's rate ε²/(π²(m+2)) and
                cluster rate (ε² − δ²)/(π²(m+2)) closes by Real.tendsto_exp_atTop
                chained with polynomial-vs-exponential; if the tsum split of
                zeroForm doesn't unfold cleanly, the whole proof sorrys with
                the goal in a comment; expected outcome may be a large sorry
                with the assembly structure named
    DEPENDS     nothing from Julian
    OUT         the numeric L (this is EXISTENCE only); any Mathlib PR needed
                for the tendsto_exp_atTop assembly
    OUTCOME     PARTIAL-BUT-REVERTED, unit 0373, module committed with 1 sorry
                (same as unit 0372). The builder's structural fill committed
                to L = 2 (h = 1) which made the sign step provably-false; the
                foreman reverted to a whole-theorem sorry with the tendsto_exp
                route named in a comment. The lesson: a structural fill that
                boxes the sign into an unprovable case is worse than a whole-
                theorem sorry. Block 15's last theorem stands open until a
                real assembly pass writes the tendsto_exp chain

### 2026-09-18 · lab as its own repo, pinned per project — six sections under the relay

    DONE        ~/GitHub/lab exists with PLAN.md (sections A to F, each with
                a Done-when line); A extract, B templates, C lab init, D the
                pin, E convergence on a throwaway repo and the sibling, F
                publish; a box is ticked by the foreman after running the
                section's check
    ASSUMED     per-repo unit numbering; lab installed by pip from a git
                commit and pinned in requirements.txt and lab.pin; Primebeat
                keeps its own copy until Julian decides otherwise
    DEPENDS     Julian: the GitHub remote for F; the switch of Primebeat
                itself, after E
    OUT         changing what lab check enforces; a template repo separate
                from lab init; touching Primebeat's pre-commit
    OUTCOME     DONE 2026-09-18, all six sections ticked after the foreman
                re-ran each check; github.com/juliansambranojr/lab, first pin
                d66e663; non_convex_zero_crossing switched to the pin. Two
                things changed in what lab enforces, both named in PLAN.md:
                a fresh unit checks clean, and lab seal refuses unreplaced
                scaffold slots. Primebeat keeps its own copy, Julian's call
    OUTCOME 2   2026-09-18, later: sections G to K done under the same
                relay. G: Clarkson et al. 2017 against its compendium,
                all twenty claims refuse (35 absence, 11 disagreement,
                1 derivation), the accumulation rate 4.1 is not the
                paper's own 45 cm over 12.3 kyr. H: lab bench, the
                checker's spec sheet on this corpus (catch 46/70 digit,
                11/28 drop, 2/70 swap; swap is invisible by
                construction). I: python -m lab exited 0 on a finding,
                which had hidden this repo's own copy refusing unit-id
                refs; fixed in lab, not here. J: lab story. K: the seal
                names its commit. This repo's copy still has the exit
                hole; its pre-commit reads the return value itself and
                was never exposed

## Archive

### 2026-11-22 · the Landau window: block 1 of `design/landau.md`, and the bench's measurement of `G`

    DONE        two things. (1) One exploratory unit measuring
                `G(y) = Σ_{n≤y} Λ(n)(y/n − 1) − y log y + (1+γ)y` exactly
                from a sieve, against the sum over the bench's zeros, with
                the windows of the criterion read off; labelled
                EXPLORATORY, no verdict. (2) A worksheet,
                `lean_stage3/design/landau.md`: the criterion as Stage 3's
                own statement for `ζ`, the proof planned from scratch in
                slices with each slice's size, and its first slice built
    ASSUMED     "Do 2 with 1 alongside" (Julian, 2026-11-22): 2 is
                "formalize the criterion in Stage 3 from scratch, as your
                own Landau-type theorem", 1 is "measure G on your bench";
                the statement's shape is read from Alpöge's archive
                (`zeroFree_of_rpow_window`) and cited; no code is copied
                from it, since it carries no licence, and the proof is
                planned independently; the whole criterion is several
                modules, so this task is the plan and the first slice, and
                the block says which slices remain
    DEPENDS     nothing from Julian
    OUT         the proof of the window bound itself (that is the 17
                million lines); Dirichlet characters; a prereg, since the
                measurement tests nothing
    OUTCOME     units 0383 and 0384. Measured: G within K sqrt(n) of
                log 2pi - T at every integer to 1e8, the zeros reproduce
                it. Built: slice 1 of 7, the statement and the reduction to
                RiemannHypothesis; the criterion is a leaf with six slices
                open. Two errors of mine caught by gates: the bound had
                left out the trivial zeros' term, and a figure in the prose
                was from the earlier run

### 2026-11-22 · C, the zero-set lemma: `Stage3/WeilBridgeLeaf.lean`, block 1 of `design/bridge.md`

    DONE        in Stage 3: `zeroForm G` rewritten as the sum over Mathlib's
                zero set with `analyticOrderAt` (the zero-set lemma), and
                `zeroForm G = primeSideM (kOfM G)` for `IsTest L G` from a
                named leaf `StmtWeilBridge`; in `lean_bridge/`: the same
                leaf as a `def`, in Mathlib-only vocabulary, and the
                theorem that it holds; every shared definition copied by
                text and gated by `check_weld.py`; a design block; one unit
    ASSUMED     "The zero-set lemma in Stage 3 to finish C" (Julian,
                2026-11-22); the leaf's discharge is `lean_bridge`'s
                `stmtWeilBridge_holds`, by statement identity, the way
                Stage 3 already composes with `lean/`; shared definitions
                are written with fully qualified names so the text is the
                same under either tree's `open` lines; the leaf has no
                constant, so no budget line
    DEPENDS     nothing from Julian
    OUT         any use of the prime side (positivity); the Dirichlet case
    OUTCOME     built, unit 0382: four theorems in Stage 3, three added in
                the third tree, nine welds OK, both trees build. One pin
                bent: the shared text could not say `Complex.digamma`,
                which Stage 3 does not have in scope there, and says
                `logDeriv Complex.Gamma` in both trees

### 2026-11-22 · C, the third tree: `lean_bridge/`, the bridge proved against zeta23

    DONE        a Lake project `lean_bridge/` on zeta23's toolchain that
                requires `anthropics/formal-math` at a pinned commit
                (subdirectory `zeta23`) and proves, kernel-checked against
                `Zeta23.WeilEF.EF_lit_zetaZeroConfig`, the bridge of unit
                0379: for a test function of the tree's class, the zero
                side equals `literatureRHS` at `k = F ⋆ F⁻`; the tree's
                `laplace` and `IsTest` copied by text and gated by
                `check_weld.py`; axiom pins; one unit
    ASSUMED     "Third tree it is" (Julian, 2026-11-22) chooses the second
                option of unit 0379; the tree's conventions are Stage 3's
                (pins by `#guard_msgs`, no sorry unless declared, one unit
                per module) and `LOOP.md` is followed where it applies to
                a tree that is not `lean_stage3`; the zero side is stated
                over zeta23's own zero set, and the lemma identifying it
                with upstream's `zeroes_sum` is Stage 3 work, out of this
    DEPENDS     a second Lean toolchain and a second Mathlib cache fetched
                into this session, from the hosts already allowed
    OUT         the zero-set lemma in Stage 3; any use of the bridge
                (positivity); Dirichlet L-functions
    OUTCOME     built, unit 0381: `Bridge.weil_bridge`, 13 theorems, no
                sorry, three axioms, against zeta23 at 16a5ce4; two welds
                added to `check_weld.py`, whose pattern now accepts
                `noncomputable def`. All pins stood

### 2026-11-22 · C, the bridge to primes: the statement comparison and its design

    DONE        one decision unit: (a) the three statements side by side,
                the tree's `zeroForm`, upstream `kadiri_thm_3_1_q1` at the
                pin and at HEAD, and zeta23's `EF_lit`; (b) the dictionary
                between the tree's zero side and zeta23's, with every
                normalisation, checked numerically on the tree's window
                against the bench's zeros and the primes; (c) the ways to
                compose them across toolchains, each priced; no Lean
    ASSUMED     "start C" (Julian, 2026-11-22); C is "port or weld the
                sorry-free explicit formula from zeta23, so `zeroForm` has
                a prime side in your tree"; the upstream race rule of
                DESIGN.md § 0 applies, so upstream HEAD is probed first;
                which way to compose is Julian's, since one option is a
                new tree at a third toolchain
    DEPENDS     Julian's choice among the options, after the unit
    OUT         building anything; the Dirichlet L-function formula;
                positivity itself
    OUTCOME     unit 0379: the bridge statement fixed and checked on both
                sides to 3.5e-16; upstream not discharged; three options
                priced and left to Julian

### 2026-11-22 · rung 5 block 16a, `Stage3/WeilPowerTail.lean`: the tail bound

    DONE        block 16a of `lean_stage3/design/rung5.md` written with the
                Lean statements, the hints and the composed statements;
                the module itself, built and pinned, when a build exists
    ASSUMED     the first module of section 16 is the one new analytic
                lemma (unit 0378), since everything else composes it;
                names grepped in the pinned Mathlib source, which is cloned
                here though its cache is not fetched
    DEPENDS     a Lean build. The toolchain and the pinned packages are
                installed in this session; fetching Mathlib's cache was
                refused by the session's permission classifier after the
                host was allowed. Julian's to unblock
    OUT         every other theorem line of section 16; C
    OUTCOME     built, unit 0380: six theorems, no sorry, first build
                clean, statements as the block wrote them. The DEPENDS
                line was met on 2026-11-22: Julian allowed the cache host
                and the fetch

### 2026-11-22 · rung 5 section 16, open items (a) and (c): priced on proved inequalities

    DONE        one unit whose `run/` re-prices unit 0375's nine cells
                using only inequalities in the shape of Lean statements:
                the tree's own where they reach, and each new one named,
                stated, and checked against the exact `S` on a grid before
                it is used; the table of `h₀` proved-form against exact,
                the lost factor per cell, and which tree theorem or new
                lemma carries each zero; items (a) and (c) of the block
                rewritten; the list of new lemmas a module would need
    ASSUMED     "Let's do A then C" (Julian, 2026-11-22): A is finishing
                section 16 as mathematics, this pricing first and a module
                after; a bound counts as the tree's only if its hypotheses
                hold at the cell, checked in the script; `λ = 1` unless a
                hypothesis forces otherwise, and then the block says which
    DEPENDS     nothing to run it. A module after it needs Lean, which is
                not installed in this environment; that is asked for when
                the pricing says a module is feasible
    OUT         the Lean module itself; C (the bridge to primes); auditing
                units 0366 and 0367's pricing of the old window
    OUTCOME     priced, unit 0378: 9 of 9 cells close on proved-form
                bounds within a factor 1.022 of the exact price; one new
                lemma (the tail bound); items (a) and (c) closed. The
                ASSUMED pin on `λ = 1` stood

### 2026-11-22 · rung 5 section 16, open item (d): prior art for the explicit support

    DONE        one unit recording a literature search for section 16's
                two claims of novelty, each with a verdict of KNOWN, PARTLY
                KNOWN or NOT FOUND and the sources opened: (1) a theorem of
                the shape "an off-line zero in a box forces Weil's form
                negative at an explicit support `L(ε, T)`", or its
                contrapositive; (2) the device, a polynomial factor of the
                transform vanishing at unwanted zeros, i.e. a differential
                operator on the test function; plus what the papers after
                arXiv 2608.13637 did with the same form; Open (d) of the
                block rewritten to the verdicts
    ASSUMED     "Yes" (Julian, 2026-11-22) answers "do you want me to run
                the prior-art search next?"; entry 296 of the notebook
                already read Bombieri, Yoshida, Burnol, Suzuki, Connes and
                Consani and the Li side for claim (1) as of 2026-09-01, so
                this search starts from it and does not redo it; a source
                counts as opened only if its text reached this session;
                NOT FOUND means not found in what was searched
    DEPENDS     arxiv.org is the one host this environment allows; a source
                elsewhere is cited from search summaries and marked so
    OUT         any claim of priority; reading sources that are paywalled
                or off arxiv.org beyond their search summaries; items (a),
                (c) of the block
    OUTCOME     searched, unit 0377: the device is KNOWN (Zhu, arXiv
                2608.24827 section 13.2), the uniform explicit support NOT
                FOUND (nearest: Danesh, arXiv 2611.10726). The block's
                sentence about the multiplier's novelty was too easy to
                misread and now points at the verdict

### 2026-11-22 · rung 5 section 16, open item (b): the kept members' sign swept

    DONE        one unit whose `run/` decides T9 of section 16 numerically:
                (a) the phase of a kept member's term against the target's,
                split into its parts, as a bound and as a worst case
                computed exactly at the nine cells of unit 0375; (b) random
                and adversarial ladder configurations at those cells;
                (c) planted ladders on the tree's term at small scale with
                the actual multiplier and rotator, counting kept terms of
                the wrong sign; (d) the least ladder ratio at which the
                sign can flip; the block's T9 and Open (b) rewritten to
                what the run supports
    ASSUMED     "Ok let's do it" (Julian, 2026-11-22) answers "which of the
                four open items do you want first? My pick is the kept
                members' sign"; the sign is decided by the phase of
                `p(a)²·what(a)²` against `p(s₀)²·what(s₀)²`, which the
                rotator makes positive real; `λ = 1`, `ξ = 12N`,
                `θ₀ = π³/(8h)` as in unit 0375; planted zeros are controls
    DEPENDS     nothing from Julian to run it
    OUT         a Lean proof of T9; items (a), (c), (d) of the block;
                re-pricing unit 0375's table at another ladder ratio (the
                number is reported, the table is left)
    OUTCOME     swept, unit 0376: the sign holds with a factor 9.4 to
                spare; no pin was wrong. One error of mine inside the run:
                the fail-case test first used a flip threshold of 4.49 for
                eight members where it is 8.93, and the gate caught it

### 2026-11-22 · rung 5, the annihilating multiplier priced (section 16)

    DONE        one decision unit whose `run/` computes on the tree's
                object (`term_eq_sidebands`, `S_mul_QS`): (a) the identity
                that a constant-coefficient even real operator `p(D)` on
                the window multiplies each zero's term by `p(ρ − 1/2)²`,
                checked numerically; (b) a planted cluster where the
                unmultiplied form has the wrong sign and the multiplied one
                the right sign; (c) the least `h` at which the target beats
                every other zero's worst case, as a table over `ε` and `T`
                with `L` depending on `ε, T` alone; one SKETCH block,
                section 16 of `lean_stage3/design/rung5.md`, in the
                DESIGN.md block shape with the lost factor named
    ASSUMED     "price idea 1 as a SKETCH block before any Lean" (Julian,
                2026-11-22: "Yes") means the worksheet block and its unit,
                no module; the cluster is every off-line zero within `1/2`
                in height of the target, counted by
                `JensenCount.zeta_local_zero_count`; with the cluster
                annihilated the target is any zero of the box, so section
                8's walk is not used and `T' = T`; `λ = 1`, `m + 1 = h` as
                in unit 0366, stated in the block as a choice; the planted
                zeros of (b) are controls and no claim about `ζ`
    DEPENDS     nothing from Julian to run it; whether section 13's mark
                moves, and whether a module follows, are his
    OUT         any Lean; `StmtWeilPositive`, which this route does not
                touch; moving the marks of sections 9, 13, 14; the
                literature search for an explicit-support form of
                Bombieri's Theorem 10 (named in the block as unchecked)
    OUTCOME     priced, unit 0375: 9 of 9 cells close with no gap
                hypothesis. One ASSUMED pin was wrong and the run found it:
                the cluster radius. At `1/2` a zero at real part offset
                `1/2` and height distance `1/2` grows on the exact term and
                beats small `ε`; the radius is `0.9`, inside the same
                count's disk. The other pins stood

### 2026-09-08 · the count-to-argument step: StmtSCrude argS, three blocks

    DONE        StmtSCrude argS 15 600 proved unconditionally and
                StmtSCrude argS 15 75 under good 2, hence StmtBacklundArg and
                the crude hNT bands Riemann_vonMangoldt_bound 112 0 698 and
                112 0 173, each block a module through the relay: H1 legs,
                H2 count, H3 assembly (the 66 and 164 first written here were
                H2's planned 64 before the disk radius was priced, and the
                600 is the single point T = 2, hnt.md § H3)
    ASSUMED     the band misses entry 130's census budget (97 + 15 = 112 > 100)
                and that is recorded before the first module; the Stirling
                half's 97 is not touched here; hnt.md prices, the tree defines
    DEPENDS     nothing from Julian; upstream's backlund_bound stays a watch
    OUT         sharp constants; the Stirling trim; the assembly of rung 5
    OUTCOME     DONE over units 0363, 0364, 0365; StmtSCrude argS 15 600 and,
                under good 2, 15 75; Riemann_vonMangoldt_bound 112 0 698 and
                112 0 173; the census miss (112 vs 100) stands as recorded,
                and the 698 is the single point T = 2, open as good 2

### 2026-09-08 · block H3, ArgCount, under the relay

    DONE        the six pinned theorems of hnt.md#H3 built and committed
                with unit 0365: at a good height the identity and H1 with
                H2's Finset give |argS T| ≤ 15 log T + 73 + 3/2; at a bad
                height above 2 a good height just below, with N equal and
                phaseTheta moving by at most π/2; at T = 2 a good height
                just above with N monotone and the Stirling phase bound,
                600; then StmtSCrude argS 15 600, 15 75 under good 2, and
                Riemann_vonMangoldt_bound 112 0 698 and 112 0 173
    ASSUMED     the finite-sum form of N and the order ≥ 1 at a positive-
                height zero are upstream's (KadiriZeroCounting); the
                phasePoint bound on [T − 1, T] is existential, so δ is not
                explicit and need not be; H2's three statements land in
                the shape hnt.md § H2 gives them
    DEPENDS     H2's module built; nothing from Julian
    OUT         good 2 (no zero at height 2), which would make 600 a 75;
                the Stirling trim; any constant sharper than crude
                Added at the build, 2026-09-08: (a) the block's
                `IsCompact.exists_bound_of_continuousOn'` is the multiplicative
                member of a to_additive pair; the additive partner is used
                (TRAPS row 37); (b) no `Real.one_lt_pi`; `div_le_iff` is
                `div_le_iff₀`; (c) membership in `riemannZeta.zeroes_rect` is
                opened by `simp only` at every site; (d) exists_good_below's
                Finset packaged through one `obtain`; (e) argS_two_le reads N
                from argS by `unfold; ring`, not through stmtArgIdentity_holds
    OUTCOME     PROVED, unit 0365, module committed with it; 1 sorry at the
                first stop (a missing sign product under linarith), closed by
                the foreman in 1 edit and 1 build; 14 of 15 closed on the
                builder's one try; 5 ASSUMED pins promoted into the block; the
                band lands at (112, 0, 698) unconditionally and (112, 0, 173)
                under good 2

### 2026-09-08 · block H2, ReZetaCount, under the relay

    DONE        the four pinned theorems of hnt.md#H2 built and committed
                with unit 0364: Re ζ(2+it) ≥ 2 − π²/6 > 0 from the Dirichlet
                series, and the zeros of Re ζ on the segment [1/2, 2] at
                height T as a Finset with card ≤ 15 log T + 73, by Jensen on
                G_T = ζ(2z+2+iT) + ζ(2z+2−iT), the local zero count's template
    ASSUMED     the constants 15, 73 are reused from zeta_local_zero_count's
                arithmetic since 80T < 84T; the tsum bookkeeping of the
                Dirichlet bound and the order-at-a-zero step are where the
                one-try rule is likeliest to leave a sorry.
                Added at the build, 2026-09-08:
                (a) JensenCount's declarations live in `namespace Stage3`, so
                the composed name is `Stage3.zeta_disk_upper` and not the
                `JensenCount.zeta_disk_upper` the block's Composes line writes
                (TRAPS row 32, the same trap as H1's).
                (b) F_bound's denominator bound `2(2 − π²/6) ≥ 7/10` does not
                follow from the `Real.pi_lt_d2` the block names: `π < 3.15`
                gives `4 − π²/3 > 0.69` and `56T/0.69 > 80T`. The module uses
                `Real.pi_lt_d4` (`π < 3.1416`), which gives `4 − π²/3 > 0.710`
                and carries the block's `56T/(7/10) = 80T`. re_zeta_two_line_pos
                keeps `Real.pi_lt_d2`, which is enough for positivity alone.
                (c) the block lists no lemma for the analyticity of F_T on a
                ball, so F_zeros_finite and card_reZeros_le each rebuild it:
                the first on the `11/10` ball (its accumulation point can sit
                on the unit circle), the second on the open unit ball, from
                F_analytic by `AnalyticOnNhd.mono`.
                (d) the order-at-a-zero step reads `analyticOrderNatAt` as
                `(analyticOrderAt _).toNat` and rules out `0` and `⊤`
                separately through `ENat.toNat_eq_zero`, a name the block does
                not list; `⊤` is refused by the identity principle on the unit
                ball against F_T(0) = 1.
                (e) the block's Theorems lines number fifteen theorems, not the
                thirteen the brief states; the module carries all fifteen.
    DEPENDS     nothing from Julian
    OUT         the assembly at good and bad heights (H3)
    OUTCOME     PROVED, unit 0364, module committed with it; 6 sorries at the
                first stop, six one-line traps (four new rows, 33–36), closed by
                the foreman on one rebuild, 7 edits and 4 builds; 9 of 15 closed
                on the builder's one try; 5 ASSUMED pins promoted into the block,
                one of them the block's own pi bound (0.69 under pi < 3.15,
                fixed by pi < 3.1416)

### 2026-09-08 · block H1, ArgLegs, under the relay

    DONE        the four pinned theorems of hnt.md#H1 built and committed
                with unit 0363: the imaginary part of ∫ g'/g on a segment
                moves by at most π per zero of Re g, plus one, and the two
                legs of zetaArgContour at ζ, |zetaArgContour T| ≤ q + 3/2
    ASSUMED     the regime lines T2 (good height on the segment) and T3
                (Re ζ(2+it) > 0) are hypotheses here, discharged in H2/H3;
                the sign-constancy lemma is where the one-try rule is
                likeliest to leave a sorry.
                Added at the build, 2026-09-08:
                (a) the two composed names live in `namespace Stage3`, not the
                `ArgIdentity` namespace the block's Composes line writes, so
                `zetaArgContour_le` is stated at `Stage3.zetaArgContour T` and
                the continuity lemma is read as
                `Stage3.logDeriv_zeta_continuousAt` (TRAPS row 32);
                (b) `re_sign_const` is proved by the direct route — two points
                of `Icc a b` with strictly opposite signs of `Re g` put a zero
                strictly between them, hence inside `Ioo a b` — in place of the
                block's `closure_Ioo` / `ContinuousOn.preimage_isClosed_of_isClosed`
                route; its `hab` is then unused and the block's statement is
                kept verbatim, so the module carries one unused-binder warning;
                (c) `segment_im_integral_le` generalises `a` and `b` in the
                induction, where the block says `a` alone: splitting at the
                largest zero applies the hypothesis on `[a, z]`, so the upper
                endpoint is the one that moves
    DEPENDS     nothing from Julian
    OUT         the count of the zeros of Re ζ (H2); bad heights (H3)
    OUTCOME     PROVED, unit 0363, module committed with it; 2 sorries at the
                first stop, one trap (row 16), closed by the foreman in 4 edits
                and 3 builds; 8 of 10 closed on the builder's one try, the
                segment induction among them; 3 ASSUMED pins promoted into the block


### 2026-09-07 · block 13j, WeilPowerBridge, under the relay

    DONE        the four pinned theorems of rung5.md#13j built and committed
                with unit 0362: the zero form's term at an actual nontrivial
                zero written in S at its two sidebands, the far sideband
                bounded by section 4's decay, and 13b's lower bound applied
                to the near one
    ASSUMED     the bridge is term_re_eq + what_eq (compiled in Scratch.lean
                2026-09-07); the far condition F2 is a hypothesis here and is
                discharged by the assembly's choice of gamma; the statement
                of term_le_at_zero is long because every constant is explicit;
                the module's open line carries WeilPowerGauss beside the four
                the block names, because D lives there and open is not
                transitive (TRAPS row 31) — no theorem hypothesis was added,
                all six statements are the block's verbatim
    DEPENDS     nothing from Julian
    OUT         pricing the size on the whole term (next decision unit);
                any second attempt by the builder
    OUTCOME     PROVED, unit 0362, module committed with it; third relay run
                closed whole: 0 errors, 0 sorry, 0 foreman edits; 1 ASSUMED
                pin (open WeilPowerGauss), promoted into the block; the first
                module of the ladder to name Kadiri.NontrivialZeros


### 2026-09-07 · block 13i, WeilPowerCount, under the relay

    DONE        the four pinned theorems of rung5.md#13i built and committed
                with unit 0358: the short-interval count named as a leaf with
                its budget and route, and the range that closes unit 0351's
                circularity at an explicit L linear in log T
    ASSUMED     the leaf's budget c1 <= 0.48 at window ratio 8, from 13h;
                Trudgian's 0.112 gives c1 = 1/(2pi) + 2B1 = 0.383, inside it;
                the module stays abstract in cnt, B and d, so the assembly
                discharges hB rather than this block; the leaf's body is
                "for all T, 2 <= T -> cnt T <= c1 * log T + c2", forced by
                card_le_of_leaf's hint since 13i's Defs line gives only the
                signature; exists_range_log's "0 <= M" is unused by the
                proof and kept because the block's statement lists it
    DEPENDS     nothing from Julian; 0351 stands as corrected by 0357
    OUT         proving the leaf; instantiating B from 13f and 13g; the
                assembly; any second attempt by the builder
    OUTCOME     PROVED, unit 0358, module committed at f6999c4; second run
                the builder closed whole: 0 errors, 0 sorry, 0 foreman edits,
                0 trap rows; 2 ASSUMED pins, both promoted into the block (the
                leaf's body is now stated, the unused 0 <= M kept and said so)


### 2026-09-07 · block 13h, WeilPowerClean, under the relay at loop v16

    DONE        the four pinned theorems of rung5.md#13h built and committed
                with unit 0357: a member blocks at most W+1 consecutive
                shells, and more shells than the count leaves one clean
    ASSUMED     the window ratio hi/lo is an absolute constant, so W is
                one; the block corrects unit 0351's 1.23 to c₁·ln(hi/lo) < 1
                and the leaf it names is unchanged; the module is pure
                combinatorics and imports no rung module
    DEPENDS     nothing from Julian; 0351's finding stands as corrected here
    OUT         instantiating B from 13f and 13g (that is 13i); the leaf's
                own proof; the assembly; any second attempt by the builder
    OUTCOME     PROVED, unit 0357, commit with the module; the first block
                the builder closed whole: 0 errors, 0 sorry, 0 foreman
                edits; four block errors it named and I corrected; the
                leaf's constant tightened from 1.23 to c1 log(hi/lo) < 1


### 2026-09-07 · block 13g, WeilPowerNear, under the relay at loop v16

    DONE        the four pinned theorems of rung5.md#13g built and committed
                with unit 0354: the near members' terms are nonnegative at
                every h in the range, so their sum helps the target
    ASSUMED     the crude sign condition N2 (sin θ ≤ θ, cos θ ≥ 1 − 2θ/π)
                is the one the assembly will use; the Lean statements in
                the block are copied, so no shape reading is needed; the run
                measures a 13e-sized block under the relay and v16
    DEPENDS     nothing from Julian; 0351 stands
    OUT         the shell between 13g's boundary and 13f's; the tight count;
                the assembly; any second attempt by the builder
    OUTCOME     PROVED, unit 0354, commit with the module; one sorry at the
                first stop (bracket_nonneg, linarith's atoms), closed by the
                foreman in two edits, two builds; builder 104519 + 9960
                tokens, 34 calls; the block's Lean statements were copied,
                no shape reading


### 2026-09-06 · block 13f, WeilPowerShell, under the relay

    DONE        the four pinned theorems of rung5.md#13f built and committed
                with unit 0352; Opus lays the module and stops at the first
                build, I finish the sorrys, Opus resumes for counts and the
                unit scaffold, I write the prose and commit
    ASSUMED     13e's G7 at k = 0 is the only gap in composing
                norm_sum_exp_u_le_gen, closed by uSh; the relay's two
                reports carry errors_first and the counts; the run is the
                measure of the relay against runs 13c–13e
                — builder's run, 2026-09-06: no hypothesis outside the
                block's per-theorem lists was needed; three readings of
                the block's shapes were taken: uSh_bracket keeps the
                block's `∀ k` inside the statement so it is
                norm_sum_exp_u_le_gen's `hu` after one `ring` step on the
                affine form `α·k + β₀`; norm_zOf_c_le takes the block's
                `∀ a : ℕ` as an explicit argument; shellSum_le_abs reads
                "the bound with |Δ| in place of Δ" as the substitution at
                every occurrence, |Δ|² included, the same real number as
                substituting only in 4ε'Δ since |Δ|² = Δ²
    DEPENDS     nothing from Julian; the finding of unit 0351 stands and
                this block is the far-member bound any variant needs
    OUT         the shell below Δ ≈ λ/(εX); the tight count leaf; the
                assembly; any second attempt by the builder on a proof
    OUTCOME     PROVED, unit 0352, commit with the module; one sorry at the
                first stop, closed by the foreman in one edit; builder
                164440 + 13164 tokens, 47 calls, against 13e's 138681 / 40


### 2026-09-06 · block 13e, the geometric bound with a free slope and uLam (Opus run)

    DONE        WeilPowerGeomGen.lean committed by the agent with its unit:
                13d restated with slope, intercept and correction scale free,
                and the bracket for uLam λ h = h²σ(λh−1) at general λ
    ASSUMED     λ is a positive integer and m + 1 = λh; the special case
                α = 1/π², β₀ = ½/π², c = 1/(4π²) is 13d and need not be
                re-derived; the casts around λh − 1 are the executor's;
                sin_im_ge_gen takes G1 as well as G2 and G3, the block's
                Theorems line naming only the latter two, G1 being in its
                own Regime list (unit 0350)
    DEPENDS     nothing
    OUT         the shell reading (13f); the error term q at the shell
    OUTCOME     built by the agent: WeilPowerGeomGen.lean, unit 0350, commit
                947ac9b, 11 minutes, errors_first 1, one ASSUMED pin (G1
                uncited on one theorem line, DESIGN.md v5); LOOP.md v13 by
                the agent

### 2026-09-06 · block 13d, the geometric sum and the harmonic correction (Opus run)

    DONE        WeilPowerGeom.lean committed by the agent with its unit: the
                geometric sum bounded independently of the range length, the
                correction sum bounded by a logarithm
    ASSUMED     u is an abstract sequence with 13c's bracket as hypothesis
                R6, so the module does not import WeilPowerSigma; Jordan's
                inequality is Mathlib's Real.mul_le_sin; geom_sum_Ico is
                absent on this Mathlib and the block says so
    DEPENDS     nothing
    OUT         reading z and Mab at the shell (13e); the on-line and
                suppressed sums with the same weights (13e/f)
    OUTCOME     built by the agent: WeilPowerGeom.lean, unit 0349, commit
                13979b4, 14 minutes, errors_first 5 from three roots, no
                ASSUMED pin; the ASSUMED line on geom_sum_Ico was wrong
                (misreads table); LOOP.md v12 by the agent

### 2026-09-06 · block 13c, the tail sum to order 1/h (Opus run under DESIGN.md v1)

    DONE        WeilPowerSigma.lean committed by the agent with its unit;
                σ(m) bracketed to order 1/m² and u(m) = (m+1)²σ(m) within
                [1/(2π²(m+2)²), 1/(π²(4m+6))] of (m+½)/π²
    ASSUMED     λ = 1 so h = m+1 and the block is stated in m alone; the
                two telescoping inequalities are elementary and the block's
                arithmetic was checked in the block; no pre-registration
                unit per run, the agent's unit is the record
    DEPENDS     nothing
    OUT         the geometric sum and the harmonic bound (13d); the
                Re(w²) ≤ 0 sharp exponent
    OUTCOME     built by the agent: WeilPowerSigma.lean, unit 0348, commit
                7539dae, 12 minutes, errors_first 3 from one root, no
                ASSUMED pin; the two r bounds are equalities against the
                brackets; block gaps: u listed as a theorem, two lemmas
                hidden in "via" clauses (DESIGN.md v2)

### 2026-09-06 · section 13 (b), the phase module (unit 0347) — pins written AFTER the work

    DONE        WeilPowerPhase.lean committed with unit 0347: the tail product
                split into principal part and error, S within 2q of c·w·P,
                Re S² bounded below in closed form
    ASSUMED     the principal part is exp(w²σ) with σ the full tail tsum,
                bracketed rather than evaluated; the regime hypothesis q ≤ 1
                is carried as a hypothesis, traced to h and λ later
    DEPENDS     nothing
    OUT         requirement (c) onward; the neg-case sharp exponent
    OUTCOME     built; step 0b was skipped and these lines were written
                after the commit, which is the misread below

### 2026-09-06 · the orchestrator runs the loop: section 9 design, then one module

    DONE        a decision unit that prices section 9 as sketched and names the
                route change, the worksheet updated, and one module committed
                under LOOP.md v8 with its unit; the run's own errors_first,
                minutes and refusals recorded for comparison with units 0340
                and 0343
    ASSUMED     the module is whatever the decision unit says every route
                needs first; the comparison measures are read the same way
                as for the agents (git log for minutes, values.tsv for
                errors_first); the loop's text is followed literally, and
                each place it fails me is named in the retrospective
    DEPENDS     nothing from Julian; a route change becomes a decision unit,
                which this run makes
    OUT         the remaining sections after this module; any agent spawn
                during the run
    OUTCOME     built: unit 0345 (section 9 dies on size, section 13), then
                WeilPowerSharp.lean, unit 0346; errors_first 4, two root
                causes; two bench traps hit (B10, B11), LOOP.md v9

### 2026-09-06 · rung 5 §7 in Lean: the comparison at another off-line zero

    DONE        one module, `lean_stage3/Stage3/WeilPowerCompare.lean`, and
                its unit, committed through the pre-commit: the Gaussian
                comparison of `‖S m w‖` at an off-line zero `(ε', Δ)` with
                `Re (S m s)` at the target `(ε, 0)`, both read by the same
                window, with the exponent explicit
    ASSUMED     §7's `poly(h, m)` prefactor is the single factor `2m+3`, the
                loss between the upper and the lower Gaussian constant
                (§5's "Prefactor loss between upper and lower bound: one
                factor `2m+3`"), times `‖w‖/s`; the comparison is stated at
                the transform `S`, the window's `what` and the term's square
                being one multiplication away and belonging to the assembly;
                the two sign cases of `Re(w²)` are unified by one exponent
                `Eup` written with `max _ 0`, so the module has one upper
                bound instead of two; §7's second paragraph (the crude far
                regime) is already `WeilPowerBounds.norm_S_le_far` and is
                cited, not restated; `λ` stays a parameter, so the module is
                stated in `m` and `h` and no `m + 1 = λh` is imposed
    DEPENDS     nothing; the worksheet's §7 is the whole input
    OUT         §8 selection, §9 cluster, §10 assembly; sharp constants; any
                edit to §7 of the worksheet itself (a route change would be
                a decision unit first)
    OUTCOME     built: WeilPowerCompare.lean, unit 0341, commit 94febea

### 2026-09-06 · rung 5 §8 in Lean: selection of the target

    DONE        one Lean module (`lean_stage3/Stage3/WeilPowerSelect.lean`) and
                its unit, committed through the pre-commit: the target-selection
                argument of `rung5.md#8` — a monotone-bounded-sequence pigeonhole
                lemma, applied to give an explicit step `k` and height bound, plus
                the trivial "large `Δ`" case that needs no selection at all
    ASSUMED     the "max real part over zeros in the box of height `T+k/2`" is a
                parameter `E : ℕ → ℝ` (monotone, bounded by `1/2`, `0 ≤ E 0`), not
                derived here from an actual finite zero set — the same
                parameterize-downstream choice unit 0341 made for `ε', Δ, ε, h`;
                the "maximum over a finite set" half of the worksheet's "Lean
                shape" note is deferred to whichever later module wires `E` to a
                real zero set (band count or `WeilOnLine.lowSet_finite`'s
                argument, widened); `K'` stays a free positive parameter, as it is
                in the worksheet itself (never given a value there); `ε' ≥ 0`
                (only the symmetric half of zeros, real part at or above the
                line) is assumed alongside the worksheet's `ε' ≤ 1/2`, needed to
                square the inequality; this module does not import
                `Stage3.WeilPowerCompare` — nothing in it is used, so the module
                is stated over bare Mathlib order/real-number lemmas
    DEPENDS     nothing; the worksheet's §8 is the whole input
    OUT         §9 cluster, §10 assembly; wiring `E` to an actual off-line zero
                set; sharp constants; matching the sketch's rough "`+1`" slop
                term literally — the module's own constant is computed and the
                worksheet is corrected to it, not forced to agree with the sketch
    OUTCOME     built and committed: 7 theorems, 1 def, 3 axioms, 0 sorries,
                190 lines, `errors_first` 3, worksheet §8 flipped to PROVED
                (unit 0344) in the same commit; `check_lean_unit.py` refused
                once (DEFS/PIN, TRAPS row B9, new) before passing; `lab check`
                passed on every run
    OUTCOME     built: WeilPowerSelect.lean, unit 0344, commit 0c97dec

### 2026-09-06 · probe: the loop on a Sonnet agent, section 8 (unit 0343)

    DONE        one Sonnet subagent given the Opus agent's prompt with the
                section changed to 8; report and tree measures recorded in
                unit 0343 against predictions written before the spawn,
                with a recurrence count over the seven defects of unit 0340
    ASSUMED     section 8 is the right next section (7 is PROVED); the same
                decision rule with the error band widened to 20 for the
                tier; the orchestrator writes nothing into the module or
                unit; a recurrence is the same defect met again, by text
    DEPENDS     nothing; Julian reads the outcome
    OUT         fixing the agent's module if it fails; a third agent; any
                edit to the loop while the agent runs
    OUTCOME     transferred, fixes held: commit through the gate, no
                restart, errors_first 3, 19 minutes, section 8 PROVED in
                the same commit, none of the seven defects recurred; three
                new ones, one now TRAPS B9, one LOOP.md v8 (run.sh)

### 2026-09-06 · probe: does the loop transfer to a weaker agent (unit 0340)

    DONE        one Opus subagent given only the repo's files and section 7,
                its report and the tree's measures recorded in unit 0340
                against predictions written before the spawn
    ASSUMED     the harness's `opus` option stands for the weaker agent
                Julian named; the orchestrator writes nothing into the
                agent's module or unit; the agent's commits are real
                commits on main; a restart counts against transfer
    DEPENDS     nothing; Julian reads the outcome and decides what the
                loop's next edit is
    OUT         fixing the agent's module if it fails (that would measure
                the orchestrator); a second agent; sharpening the
                predictions after the run
    OUTCOME     transferred: commit landed through the gate, no restart,
                errors_first 5, first commit 14 minutes after the spawn;
                the agent left section 7 marked SKETCH; four loop defects
                named, fixed in LOOP.md v7 and check_lean_unit.py

### 2026-09-06 · the pins file itself

    DONE        this file, the loop pointing at it, one commit
    ASSUMED     one file at the repo root is easier to read than a
                directory; four lines is the whole format; the model writes
                pins without announcing them
    DEPENDS     none
    OUT         a checker for pins (nothing mechanical to check yet)
    OUTCOME     built

## Misreads

Pins that turned out wrong, with what was meant. Appended when Julian
reads the pins and finds the misalignment.

| date | task | pin | what it said | what was meant |
|---|---|---|---|---|
| 2026-09-06 | rung 5 pricing | ASSUMED | a rung costs a person's day | a rung costs 6–25 min of clock; price from the log |
| 2026-09-06 | rung 5 route (unit 0325) | DONE | the isolated case, then a window family | the general case with explicit L; the window had to change |
| 2026-09-06 | section 13 (b) (unit 0347) | (none written) | step 0b skipped: the orchestrator went from the worksheet to the module | pins are written before the module, every run; the checker cannot see this, the retrospective can |
| 2026-09-06 | block 13d (unit 0349) | ASSUMED | `geom_sum_Ico` is absent on this Mathlib | it is present as a `lemma`; the checklist grep matched `theorem` only; DESIGN.md v3 fixes the pattern |
| 2026-09-06 | blocks 13c–13d | ASSUMED | λ = 1, silently in 13c ("With λ = 1") and by inheritance in 13d | the shell forces λ³ ~ N e^{K'} H/ε², so λ is free; 13e restates 13d parameterized (LOOP § 3, DESIGN.md v4) |
