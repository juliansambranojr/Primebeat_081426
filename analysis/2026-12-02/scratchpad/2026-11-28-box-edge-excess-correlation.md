# Box for corner-cloud: does the zeros' known correlation explain unit 0642's edge excess?

From the Mac session, 2026-11-28. Julian asked for the box ("Add a box") and said where it goes:
"Track and corner cloud to run". It is in the Mac's `notes/TRACK.md` under Next.

## Why

Unit 0642 (corner-edge-excess) counts cells near the corner's edge that fall below a twentieth of
their root-square size: 309 observed over the twelve edges, against 239.2 for the fifty-term
benchmark, which keeps each zero's true amplitude and gives it an independent random phase. The
same factor near a third shows at a fiftieth and a tenth.

The repo has already seen the zeros' repulsion through the primes: O64 run 2 (notebook entry 103)
reproduces the true zeros' spacing statistics from prime counts, and unit 0474
(the-beat-between-neighbouring-zeros) finds neighbouring zeros' residuals moving against each other.
Unit 0642's benchmark leaves that correlation out. Entry 103's open line also notes that a pair
correlation test has not been done on this bench.

## The box

Recount unit 0642's twelve edges and two rays, at its three thresholds and with the same zeros,
against three benchmarks:

1. 0642's own: true amplitudes, independent phases.
2. Heights drawn as GUE spectra unfolded to the zeros' density, which carry the known repulsion.
3. Heights with independent (Poisson) spacing at the same density, as a control.

Benchmarks 2 and 3 compute their amplitudes from their own heights, by 0642's formula.

## Decision rule

Locked in a prereg (`preregs/FORMAT.md`) before the run, and able to fire both ways: the GUE
benchmark reaching the observed counts says the known correlation accounts for the excess; the GUE
benchmark staying near benchmark 1 says the excess is left unexplained. The verdict line is Julian's.

## Done when

A unit reports the observed counts beside all three benchmarks, on the same edges and zeros, with
the prereg's hash matching its sidecar.
