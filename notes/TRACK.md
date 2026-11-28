# Track

What is running, what is done but not committed, what is next, and what we do not have. The Track pane
beside the chat draws this file. Any session may edit it: the Mac session in place, a cloud session by
committing and pushing it (the pane reads the Mac's copy, so a pushed edit shows after it is pulled).

Format: one `## ` heading per section, one `- ` line per item. An item may end with
`(progress: <file>, <regex>, <total>)`; the pane counts the lines of `<file>` that match `<regex>` and draws
a bar out of `<total>`.

## Running

- Cloud corner-cloud: open-corner exploration on branch claude/corner-cloud, units 0640-0659
- Mac: watcher on claude/corner-cloud, checks every 2 min for notes/corner-questions.md and pings this session
- Cloud corner-cloud: zeros6 (2001052 zeros) and the 3b answer pushed (73252ce)
- Cloud corner-cloud: the Mac's check of 0640-0641 (cd7bdb4); answer 5 yes, log 0642 and 0643 (906058b); answer 6 (a), the faster parity route (86c284a)
- Cloud corner-cloud: Julian's answers pushed (8b7d047): follow up the edge excess; C parity run on rows 93+ in the cloud; 2-million-zero table; lead 1 does finite-row certificates

## Done, not pushed

- TuringRun600 built on the Mac: TuringRun600.zeros_on_line_up_to_600, every zero with 0 < Im <= 601.605 is on the line, three standard axioms; 56 steps in 2144 s; committed with its 28 generated files and unit 0625 (turingrun-six-hundred)

## Next

- Merge claude/corner-cloud here (Julian's word)
- Restore the teleport stash; re-lock folders only if Julian asks

## We do not have

- The zero result for the whole table: rows 1-25 have no assumption; outside the open corner it needs RH and the π list on rows 26-92
- Exact π for the deep cells of rows 26-92: the kernel cannot reach rows near 92; the RH route reaches 362 of 3886 cells, at unproved floors (unit 0621)
- Any theorem in the open corner (depth >= 17, row >= 93, below both lines)
- A rebuild of Mathlib itself, or a second independent kernel, for the RH proof: the project built from source on the Mac (unit 0622), Mathlib came from its official cache
- Porting lean/ to the RH proof's toolchain (v4.37.0-rc1) so RH is a theorem in our kernel: set aside by Julian 2026-11-27; it removes the RH input, proves no new cell
- Local main commit d7172ee: 4 mail files from 2026-10-12; stays local (Julian, 2026-11-27)
