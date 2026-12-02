---
id: 0626
date: 2026-11-28
type: measurement
title: The fast route to π(2^m) mod 2 on the Mac: rows 81 to 92 match the π list, and row 93 is odd
refs: [none]
supersedes: []
follows: 0625
sealed: false
---

**Question.** Does corner-cloud's fast route to the parity of `π(2^m)` agree with the π list on rows `81` to `92` when run on the Mac, and what parity does it give for row `93`, where the list ends?

**What ran.** Corner-cloud's code at commit `3b060cfc` (`read.src.commit`), copied by `git archive`, built on the Mac with Apple clang and libomp. `fast.c` computes `S(2^m)`, the sum of `2^ω(n)` up to `2^m`, `mod 2^64`, and from it `π(2^m) mod 2`. `run/fast.c` is the same file as at that commit (`read.src.same.fast.c` true), and so are `run/dsum2.h` (`read.src.same.dsum2.h` true) and `run/test_dsum2.c` (`read.src.same.test_dsum2.c` true). `runrows_mac.sh` is the Mac's copy of the driver: the thread count set to the Mac's performance cores, and the wall time taken by python. `run/read.py`, by `run/run.sh` through `lab run`, reads the logs and recomputes each row's parity from the π list in `run/pi_2pow.txt`, which holds `read.rows.pi_list_rows` 93 rows, `0` to `92`.

**Checks before the new rows.** The hull-walk divisor sum agreed with the plain loop on `read.src.test_dsum2.tests` 203031 tests, with `read.src.test_dsum2.bad` 0 bad. Row `72` gave the same `S mod 2^64` as the cloud's line in the handoff note (`read.check.row72.S_equals_cloud` true). Rows `72` and `76` gave the list's parity (`read.check.row72.parity_equals_list` true, `read.check.row76.parity_equals_list` true). The handoff note records no S for row `76`, so only its parity was compared.

**The rows.** The run covered `read.rows.rows` 13 rows, `read.rows.first` 81 to `read.rows.last` 93, with c and L set by the driver's rule on every row (`read.rows.params_as_driver` true). Of the `read.rows.rows_with_list` 12 rows the π list covers, `read.rows.rows_match_list` 12 give the list's parity. The list column written in the log equals the parity recomputed here (`read.rows.log_list_column_equals_recomputed` true), and each row's `S mod 4` column agrees with its `S mod 2^64` (`read.rows.S_mod4_column_consistent` true).

**Row `93`.** The route gives `π(2^93) mod 2` as `read.rows.row93.parity` 1, so `π(2^93)` is odd. Its `S mod 4` is `read.rows.row93.S_mod4` 3 and its `S mod 2^64` is `read.rows.row93.S_mod_2^64` 13864364954426550547. The split took log2 c = `read.rows.row93.lc` 27 and log2 L = `read.rows.row93.lL` 39. No list here holds `π(2^93)`, so this parity is checked only by the route's agreement on the rows below it.

**Time.** The `13` rows took `meta.read.meta.time.seconds_total` 35691.6 seconds of wall time, `meta.read.meta.time.hours_total` 9.91 hours. Row `92` took `meta.read.meta.time.seconds_row92` 6829.9 seconds and row `93` took `meta.read.meta.time.seconds_row93` 9663.8. A least-squares fit of log2 of the wall time gives a slope of `meta.read.meta.time.log2_seconds_slope_per_row` 0.419 per row.

**What it shows.** The fast route reproduces the π list's parity on every row from `81` to `92`, and gives row `93`'s parity as odd. With row `93`'s parity known, unit `0617`'s parity certificate can apply to row `93`'s cells whose Lucas support lies in rows of known parity; that step is not taken here. Exploratory; no outcome marked.
