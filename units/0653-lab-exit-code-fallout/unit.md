---
id: 0653
date: 2026-11-29
type: instrument-fix
title: "Once `python3 -m lab` reported its exit code, units and tests that had always failed showed; the smoke fixtures, unit 0598, the baseline and the tests are fixed"
refs: [none]
supersedes: []
follows: 0652
context: commit 82792aaa made `lab/__main__.py` raise `SystemExit(main())`; before it every `python3 -m lab ...` exited 0, so a failing `lab check` read as clean (unit 0650 was committed twice while failing). With the code reported, units and tests that had been failing unseen surfaced; Julian asked for them to be fixed
sealed: false
---

**Question.** With `python3 -m lab` now reporting its exit code, which units fail `lab check` and which tests fail, and can each be fixed or deliberately baselined?

**What ran.** `run/check.py`, through `lab run`: in a throwaway worktree at each of two commits, `lab check` on every unit, `utilities/check_refs.py` against `utilities/refs_baseline.txt`, and the full test suite. The commits are `fallout.commits.before` 82792aaa (the exit-code fix alone) and `fallout.commits.after` ed99b52f (the fixes below). Results in `run/fallout.json`.

**What it shows.** Of `fallout.before.units` 330 units, `fallout.before.units_failing_check` 14 failed `lab check` at the earlier commit, `fallout.before.units_failing_not_baselined` 12 of them outside `utilities/lab_check_baseline.txt`. At the later commit `fallout.after.units_failing_check` 9 fail and `fallout.after.units_failing_not_baselined` 0 lie outside the baseline: 0000, the permanent failing fixture, and 0308 to 0315.

The suite went from `fallout.before.tests_failed` 16 failed, `fallout.before.tests_errors` 4 errors and `fallout.before.tests_passed` 378 passed to `fallout.after.tests_failed` 1 failed, `fallout.after.tests_errors` 0 errors and `fallout.after.tests_passed` 397 passed. The one left is `tests/test_phase7.py::test_settings_has_stop_check_response_prefix`: `.claude/settings.json` has no `check_response_prefix` Stop hook. That file configures the session harness and is left for Julian.

`check_refs.py` reports `fallout.after.refs_broken` 14 breaks at both commits, `fallout.after.refs_broken_not_baselined` 0 of them outside `utilities/refs_baseline.txt`, and exits `fallout.after.refs_exit` 1 on any break, baselined or not. The gate is the pre-commit's comparison with the baseline.

**The fixes.**

- `lab/check.py`: the smoke fixtures 0000 to 0004 are exempt by name from the refs and question.md rules, and from nothing else. 0000 still fails on its unmatched numbers, which is what it is for.
- `units/0598-offline-gain`: a count spelled in words, reworded.
- `utilities/lab_check_baseline.txt`: units 0309 to 0315 baselined. They predate the refs and question.md rules; filling their question.md needs the session transcripts, which are on the Mac. Each line says to backfill there and remove the line.
- `tests/test_phase1.py`, `tests/test_phase2c.py`: the fixtures write `refs: [none]` and a filled question.md with its sources.log, as `lab new` and `lab check` require. The state-line test asserted that `check_refs.py` exits 0, which fails whenever the baseline holds an entry; it now applies the pre-commit's rule, no break outside the baseline.

**Comparability.** No measurement script changed. Every number in this branch's corner units and in the locked preregs stands as recorded; what changed is whether `lab check` and the suite say so truthfully.

**Open.** Backfill 0309 to 0315 on the Mac and remove their baseline lines; Julian's call on the Stop hook.
