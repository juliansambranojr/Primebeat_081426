---
id: 0675
date: 2026-11-30
type: literature
title: "The Gelfond-Schnirelman route since 2005: the one-variable ceiling is psi(N) > 0.85992 N, every fixed weight stays below the full strength of psi, and no source found answers Pritsker's Problem 1.4; a full answer gives the prime number theorem at most"
refs: [none]
supersedes: []
follows: 0674
context: Step 3 of the three-step Gelfond-Schnirelman plan; Julian's overnight queue, item C1 (notes/QUEUE_2026-11-30.md); web searches and a fetch of arXiv 2604.15157, with Pritsker 2005 read earlier the same day; no run of the method
sealed: false
---

**Question.** Has anyone answered Pritsker's `Problem 1.4` since `2005`, or pushed a weighted or many-variable Gelfond-Schnirelman bound to the full strength of `ψ`?

**What was read.** Pritsker, "The Gelfond-Schnirelman method in prime number theory", `Canad. J. Math. 57 (2005)`, `arXiv 1307.5361`, read this day through its HTML text. Bazzanella and Sanna, "Another factor of integer polynomials with minimal integrals", `arXiv 2604.15157` (`April 2026`), read in full. Two web searches for later work. `run/literature.py` records the cited constants and their sources.

**The one-variable ceiling.** Bazzanella and Sanna cite Pritsker's Theorem 3.1 ("Small polynomials with integer coefficients", `2005`): the limit of the integer Chebyshev exponent on `[0, 1]` lies between `literature.one_variable_ceiling` 0.85992 and `literature.C_upper` 0.86441. They state that the method in one variable cannot give more than `ψ(N) > 0.85992·N` for large `N`. Unit 0674 measured higher shares at small `n`; the ceiling is a limit in `n`.

**The weighted form.** Pritsker's Corollary 1.2 gives `∫₁^x ψ ≥ 0.99035·x²/2` (`literature.weighted_best_fixed` 0.99035) for one fixed weight. His Proposition 1.3 proves that every fixed weight stays below the full strength of `ψ`, from Littlewood's oscillation theorem. His `Problem 1.4` asks whether a sequence of weights reaches it.

**Since then.** No source found answers `Problem 1.4`. Bazzanella and Sanna study the polynomials of minimal integral and find a factor of degree share `literature.factor_share_2026` 0.8333 (Theorem 1.4), with `literature.factor_share_conjectural` 0.938 suggested by a computer check. They state no new bound on `ψ`, and they mention no weights and no many-variable form.

**Decision.** Step 3 of the plan reads as the plan said. `Problem 1.4` is open. A full answer gives a lower bound on `ψ` at the strength of the prime number theorem, at most. RH needs the gap at square-root size, and nothing in the method gives that. The route does not supply B7.3's second evaluation. No outcome marked.
