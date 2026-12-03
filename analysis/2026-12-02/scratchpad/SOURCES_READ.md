# Other authors' texts read in the session, recorded here by title and hash

The session read these three texts from the scratchpad. Their full text stays out of this public repo,
because the texts belong to their authors. Each line gives what identifies the file that was read.

| File in the scratchpad | Title | Authors | Lines | sha256 |
|---|---|---|---|---|
| `guide_txt/guide.txt` | The proof of the Riemann hypothesis announced by L. Alpöge. Its architecture: the statements, the flow, and why each idea calls for the next | as printed in the file | 629 | `565fbd2ff81b99a91dcfd61ae16b5085b04097e395e317a7bd2145760423e03d` |
| `guide_txt/zeta.txt` | The Alpöge–Claude proof of the Riemann hypothesis explained for the Riemann zeta function (working draft, 21 November 2026) | Claude Fable 5.2, Codex Astra 6.2, and Gemini Carbon, at the behest of Michael O. Rubinstein | 9730 | `6f018b9e935482d4b74afd133fde0ef19ef1cf6427412dcb6d1131f77de38d1d` |
| `ihes_note/note.txt` | A preliminary note on Alpöge's proposed proof of the generalized Riemann hypothesis | Robin Zhang | 3754 | `a0118b733927cc0c0e428430d8e0d4758c024402b7b79ba5b21da96d6f72e3fa` |

The third file is the text of https://www.ihes.fr/~rzhang/files/GRH%20note.pdf, taken with `pdftotext` on 2026-12-02.

## The three result files

- `O100_two_adic_depths.json` and `O100_two_adic_power.json` are in this copy at
  `corner-wt/units/0645-binary-cells/run/`, byte for byte the same as the scratchpad's `corner-wt/results/` copies.
- `O101_edge_correlation_power.json` is at `corner-wt/O101_edge_correlation_power.json`, beside its script.
  The pre-commit hook freezes every `results/` folder, so the file sits one folder up from where the run wrote it.
  sha256 `a1779ae49b453fb8372929ba8fded3997dbf3dde97244398b1eeaed75a45a705`.
