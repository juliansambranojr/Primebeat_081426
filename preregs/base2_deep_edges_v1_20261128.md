# Prereg — base 2's edge excess on its own, on depths never counted (v1)

STATUS: LOCKED on Julian's word, 2026-11-29 ("Lock and run it"). Drafted 2026-11-28 at his word ("Test base 2 on
its own then", "Scope", "Build it"). The text is committed before `O104_base2_deep.py` runs.

## Background

Unit 0651 (edge-excess-multibase): pooled over 24 bases, no excess near zero on the edges (`consistent_with_chance`);
base 2 alone stood highest, 130 against a null mean of 72.81 (p 0.066), which that design cannot settle for one base.
One base-2 table's count spreads too widely under shared random phases, but its depth windows are uncorrelated
(`analysis/2026-11-28/o104_base2_deep/`), so a long run of depths gives replicates. The deep engine
(`notes/2026-11-28-deep-engine-scope.md`) makes depths to 15000 computable.

## Primary hypothesis

- H1 (`excess_real`): on base-2 edges at depths 601–15000, the zeros' sums come near zero more often than the same
  zeros give with one random phase per zero shared by all cells.
- H0 (`consistent_with_chance`): the count lies inside that spread.

Predicted direction under H1: above.

## Provenance disclosure (required reading)

- **The primary arm is blind.** No run has computed a base-2 edge cell deeper than depth 600 on the true zeros:
  unit 0642 stopped at 600, O102 at 600, O103 at 400, the design checks used synthetic heights only. The validation
  (`results/O104_validation.json`) computed true-zero cells at depths 601–1500 and printed, for that band, how many
  cells lay near zero at a twentieth (90 at 601–1000 and 75 at 1001–1500, with the first 10000 zeros), and no null
  or comparison: those counts are disclosed here and were not used to choose anything.
- Base 2's shallower edges (depths to 600) and its O103 share have been seen, and suggested the test.
- Edge `q = 1` is left out: it reaches row 1, where the deep engine's integral does not hold.
- The power study ran with `O104_base2_deep.py` before its run function was appended (sha256 then
  `39c10333bef31b3c75a6cee27afafe3f75cda4188271a16814c82a0008cbf6ae`); the engine's functions are unchanged.

## Locked parameters

| parameter | value |
|---|---|
| zeros | `imported/odlyzko/zeros6`, sha256 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`; first `K = 10000` |
| cells | base-2 edges `row = depth + q`, `q ∈ {2, 3, 4, 6, 8, 12, 16, 24, 32}`, depths 601–15000: 129600 cells, in 48 windows of 300 depths |
| term | the deep engine's closed form (third-order endpoint expansion of the exact integral), each cell over its scale `2^(r/2) (1 + 2^(−1/2))^d`; validated against the exact engine (`results/O104_validation.json`, sha256 `27abda49362420731365d6d3a0bab4b3fc2ae0c7f51aba20c5f95b1dd1c7c78c`): no cell classified differently at any threshold, depths 17–1500 |
| quantity | each cell's zeros' sum (the smooth part left out, as in units 0642 and 0651), against `t = 0.05` of its root-square size |
| null | 1000 draws; every zero's term in every cell multiplied by `e^{iθ_k}`, one `θ_k` per zero, uniform; `numpy.default_rng(20261202)`; terms in complex64 for the draws |
| statistic | the count over all 129600 cells |
| script | `O104_base2_deep.py`, no flags, sha256 `a779fc0313248480b324d213e165648bae1ce403d7374d728fc314923b81fb92` |

## Null and p-value

`p = (1 + #{null counts ≥ observed}) / (1 + 1000)`, one-sided.

## Decision rule (locked before data)

- `compromised` — the zeros file's or the validation file's sha256 is not the locked value; the validation does not
  report identical classification; or the draw with every `θ_k = 0`, through the complex64 terms, differs from the
  observed count (float64) by more than two cells. The run executed and the data is corrupt for reasons unrelated to
  the hypothesis; no verdict.
- `excess_real` — `p ≤ 0.01`.
- `consistent_with_chance` — `p ≥ 0.10`.
- `ambiguous` — anything else.

Precedence: `compromised` > `excess_real` > `consistent_with_chance` > `ambiguous`.

## Power (computed before the lock, synthetic data only)

`O104_power.py`, output `results/O104_power.json` (sha256 `24b597490e4cc06b2edf6d122058e628b25f7a5526a9750e5cdda8cfff645ad7`). It reads no zero: 10 GUE sets of 10000 heights
(O101's generator, seed 7601), each through the same cells, against 200 shared-phase draws (seeds 7602 + set).

| synthetic truth | `excess_real` | `consistent_with_chance` | `ambiguous` |
|---|---|---|---|
| a GUE set, its own phases | 0.0 | 1.0 | 0.0 |
| the same, count raised a third | 0.0 | 0.5 | 0.5 |
| the same, raised two thirds | 0.6 | 0.0 | 0.4 |
| the same, raised four fifths | 0.8 | 0.0 | 0.2 |

The null spreads with sd 0.175 of its mean, pooled over the 48 windows (each window alone 1.125), the windows
uncorrelated (median mean correlation 0.0009). The rule never cries `excess_real` on a plain set; it catches an
excess of four fifths, about base 2's ratio in O103, in eight sets of ten and two thirds in six; it cannot see a third.

## Pre-specified secondary analyses

The count at `t = 0.02` and `t = 0.1`; the observed-to-null ratio in each window; the mean correlation between
windows in the null. Reported, no verdict.

## Falsification

`excess_real` says base 2's deep edges sit near zero more often than shared random phases allow: an arrangement of
the true zeros seen through base 2's comb. `consistent_with_chance` says no excess of two thirds or more is there; it
does not exclude a smaller one. Neither tests edge `q = 1`, other bases (unit 0651), or zeros above 10000.

## Compute

About ten minutes: the closed form for 10000 zeros in 129600 cells, streamed against 1000 draws, and once more with
every phase zero.

## Reproducibility

Deterministic, no flags, seed as locked. Output `results/O104_base2_deep.json` by `guarded_write`.

## Lock chain

- `lock_written_at`: 2026-11-29T00:16:26Z
- `pre_compute_sha256`: in the sidecar `preregs/base2_deep_edges_v1_20261128.sha256` (written at lock)
- `run_start_at`: (fill at run)
- `run_end_at`: (fill at run)
- `post_compute_sha256`: (fill after run; must equal pre-compute)
- `locked_by`: claude-on-julian-authorization ("Lock and run it", 2026-11-29)

## Run record

Appended after the run. This append changes the file's hash; the no-drift check is that `post_compute_sha256`
below, taken before this section existed, equals the sidecar.

- `run_start_at`: 2026-11-29T00:16:35Z
- `run_end_at`: 2026-11-29T00:25:05Z
- `post_compute_sha256`: 90c839344980906f203f0847761ca07ae9f2015b273ebe1a1ccf0f8371cb3e9c
- sidecar `base2_deep_edges_v1_20261128.sha256`: 90c839344980906f203f0847761ca07ae9f2015b273ebe1a1ccf0f8371cb3e9c — match
- integrity: `zeros_sha_ok` true, `validation_sha_ok` true, validation classification identical, zero-phase count 5843 equals the observed 5843; `integrity_ok` true
- primary (129600 cells, `t = 0.05`): observed 5843; null mean 4890.08, sd 800.84, 5th–95th percentile 3754.75–6396.0; `p` = 0.12087912087912088
- secondary: `t = 0.02` observed 2512, null mean 1953.48, `p` = 0.08091908091908091; `t = 0.1` observed 10909, null mean 9746.17, `p` = 0.2007992007992008; mean correlation between windows in the null −0.0018; observed-to-null ratio by window: median 0.722, mean 1.212, from 0.0 to 11.533, above one in 15 of 48 windows
- mechanical output of the decision rule: `consistent_with_chance`
- output: `results/O104_base2_deep.json`
- `verdict`: `consistent_with_chance` — base 2's unseen deep edges show no excess of two thirds or more (four fifths caught 0.8 of the time); the count is about a fifth over the null mean, carried by a few windows, unproven. (Julian's word, 2026-11-29: "the line is fine")
