# The design loop

version: 23

What LOOP.md is for the executor, this file is for the orchestrator. One
worksheet block, from the sketch to a briefed agent to a checked unit.
The executor never designs; the orchestrator never proves. Unit 0348.

The worksheet prices; it never defines. Every object in it is a tree name
with the lemma that connects it to the rung's statement, and the statement
itself is copied from the tree to the worksheet's head and restated nowhere
(unit 0361: the worksheet's own notation read a zero at one sideband, and
eleven modules followed the paragraph instead of `termW`).

## 0. Conventions of the tree

Moved here from `CLAUDE.md` on 2026-09-18 so that the rules file carries
rules and pointers only; this section is the pointer's target.

Toolchain v4.32.2, PNT+ pinned at 47fa486; the bench's `lean/` stays on
v4.28.0. Composition across the two is BY STATEMENT IDENTITY ONLY, gated
by `utilities/check_weld.py`.

- **Leaves.** Open analytic assumptions are named Props (Stmt*), each
  with a citation shape, a crude-constant budget and a discharge route.
  Never add a leaf without its budget and route; never call a leaf
  discharged without a pinned theorem.
- **Crude-explicit is the spec.** Constants are chosen for provability.
  Chasing literature-sharp constants is scope creep.
- **Upstream race.** Before building a leaf, probe upstream HEAD; a pin
  bump may discharge it for free.
- **Pins.** Parity per module, `#guard_msgs` on `#print axioms`,
  attribute on its own line. Lean traps and verified names: `TRAPS.md`.
- **Declared sorries.** A module may carry sorries when the block names
  them as OPEN and the unit's `values.tsv` records the count
  (`check_lean_unit.py`, LOOP v21).

## 1. The block

Every section or sub-section of `lean_stage3/design/<rung>.md` that an
agent will build is written in this shape before the brief. Placeholders
in angle brackets; delete a line only when it has nothing to say.

    ### <id> <title> — SKETCH | PROVED (unit <NNNN>)
    Objects.   <each quantity, defined, with its size at the working point
                w = (ε' + iΔ)h, s = εh, m + 1 = λh>
    Sizes.     <what beats what and by what factor; the lost-factor check:
                any factor that grows with m or h between an upper and a
                lower bound is named here or the block is not done>
    Regime.    <every hypothesis as a one-line inequality, each named>
    Defs.      <each definition the module introduces, name and body; the
                checker counts `^def` and `^theorem` apart, so a def listed
                as a theorem breaks the unit's counts (unit 0348)>
    Theorems.  <one line each: name — hypotheses by the names above —
                conclusion in symbols; from block 13g, the Lean statement
                verbatim, which the builder copies (unit 0352: the three
                shape readings it had to pin). Every lemma the proof will state is a
                line, the telescoping identities included; a "via" clause is
                a lemma without a name and the count will not reconcile. The
                executor copies these into the module header; a hypothesis
                it needs that is not here is a design gap, recorded as an
                ASSUMED pin and reported>
    Composes.  <existing Lean theorems it uses, full names, grepped; from
                block 13g the exact statements are quoted here, so the
                builder opens no other module (unit 0352: the 430-line read
                of the composed module was the first pass's largest cost)>
    Module.    <file, namespace, the pinned theorems (three or four)>
    Open.      <the one number that decides the next block, or "none">

## 2. The checklist, before the brief

- [ ] Pins for the block in `PINS.md` § Current (DONE, ASSUMED, DEPENDS, OUT).
- [ ] Every theorem line has its hypotheses; none says "suitable". A sign or
      positivity the proof idea uses is cited on that line even when it is
      already a Regime line (unit 0350: `sin_im_ge_gen` used G1 uncited).
- [ ] Every constant is a number or the name of an existing theorem.
- [ ] A termwise comparison on the Sizes line is checked by hand at the smallest index it
      covers (unit 0632: `lz n ≤ Λ n` was claimed for all n and fails at n = 2, where
      `lz 2 = 1 > log 2`; the bound by 1 was the one the proof needed).
- [ ] Sizes carries the lost-factor check, with the factor named or "none".
- [ ] Every name under Composes exists: one grep, full path, no `cd`, the
      pattern `theorem NAME\b\|lemma NAME\b` (unit 0349: `geom_sum_Ico` is a
      `lemma`; a `theorem`-only grep declared it absent and the block said so).
- [ ] The block's arithmetic was checked once by hand in the block itself,
      not in the session.
- [ ] Every window parameter (`λ`, `h`, `m`) is free in the block unless the
      block says why it is fixed (blocks 13c–13d fixed `λ = 1` silently and
      13e had to restate 13d with the slope free).
- [ ] The brief names one block and one module. A dotted block id carries its slug on
      the Module line (`B6.1` → `b61`), since the checker reads the slug from the header
      (unit 0627, TRAPS B12). A Regime line the proof does not use is dropped from the
      Theorems line (unit 0627: `θ < 1` carried unused).
- [ ] A hint that builds a derivative with `.neg`, `.mul` or `.cexp` matches it to the target
      by a typed `have` and `congr_deriv`, never `convert` (unit 0631: `.neg` gave a Pi
      negation, and `convert` descended into instances; TRAPS 4, 41). The inner derivative is
      typed too, `have h1 : HasDerivAt (fun z : ℂ => -z) (-1) x`, never `(hasDerivAt_id x).neg`
      (unit 0634: that left `(-id) x` in the goal, which `ring` would not match; TRAPS 153).
- [ ] A Composes name is quoted with the namespace it is declared in (unit 0635:
      `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` sits in `ArithmeticFunction`), and no
      local name of the block is a notation the module opens (`L` under `LSeries.notation`,
      TRAPS 154). A hint for `s ≠ 0` from `1 < s.re` is
      `fun h => by rw [h, Complex.zero_re] at hs; linarith`, never `by simp [h] at hs`
      (unit 0636: the `simp` left `1 < 0` unclosed).
- [ ] Composes quotes each statement, never "as quoted in <block>" or "statements there"
      (unit 0637: the builder copied B7.2.4's call from another file rather than open B7.2.4).
      A helper the Proof line states for two theorems is a Theorems line (unit 0637:
      `integrand_norm_le`).
- [ ] Every lemma name on the Proof line is grepped like Composes (unit 0638: the hint's
      `integral_mul_left` does not exist at the pin; `integral_const_mul` does). A name made by
      `@[to_dual NAME]` has no `theorem NAME` line: grep `to_dual NAME` and read the source
      lemma's statement (`csInf_le` is the dual of `le_csSup`, `ConditionallyCompleteLattice/Basic.lean:197`).
- [ ] An integral or lintegral rewrite that holds only on the domain names the set form,
      `setIntegral_congr_fun` or `setLIntegral_congr_fun`, and quotes it under Composes (unit 0639:
      `∫⁻ ofReal g = ∫⁻ ∑' ofReal Fn` holds on `Ioi X` only). A hypothesis no step of a theorem's
      Proof uses is dropped from that theorem's line (unit 0639: P6 on `iteratedDeriv_eq_Mk`).
- [ ] A hint `have h := lemma args` whose lemma still has an implicit binder after `args` is written
      with its type, `have h : ∀ {s : ℂ}, … := fun hs => lemma args hs` (unit 0642: the bare form left
      `s` unassigned at two sites, 11 error lines; TRAPS 156). A name declared inside `namespace Foo` has
      no `theorem Foo.bar` line: grep `theorem bar` in the files that open `namespace Foo` (unit 0642).
- [ ] The Module line's imports are grepped like Composes, never "as X does" (unit 0628:
      the block said ExplicitBump imports MediumPNT; it imports only Mathlib). With two
      builders in the tree, each brief says to stage only its own `import` line of
      `Stage3.lean` (`git add -p`): unit 0627's commit carried 0628's import while 0628's
      module was untracked, and HEAD did not build between the two commits.
- [ ] Objects are the tree's own definitions, and the lemma that connects the
      block's quantity to the theorem the rung states is named on the Objects
      line (for the zero form: `term_re_eq`, `what_eq`, block 13j). A block
      priced on a stand-in for the term is not a block (units 0359–0360 priced
      `Re(S(w)²)` for one `w`; the term has two sidebands).
- [ ] A section's mark moves to PROVED, DEAD or OPEN only in a commit whose
      unit carries either the module or a script in `run/` that computes on
      the tree's object as named above, and a death names which of the rung's
      quantifiers it kills (uniform in `T`, or for a fixed configuration).
      Unit 0359 marked DEAD what a fixed configuration closes.
- [ ] A hint on a product of three bounded factors names the factorwise
      chain, never `nlinarith` (unit 0352: the run's one `sorry`; `nlinarith`
      multiplies pairs). A Composes entry is the name that resolves, without a
      `to_additive` aside when the additive name has its own `theorem` line
      (unit 0352: `Finset.sum_congr`).
- [ ] A hint that ends in `linarith` or `nlinarith` on hypotheses carrying a
      division names the `ring` identity that lines the atoms up: linarith
      takes each product as one atom (unit 0354: the run's one `sorry`). A
      step the hint states as a consequence ("`θ ≤ π/2` from N2") names the
      inequality that clears the denominator.

## 3. The brief

Fixed text; fill the brackets. Nothing else goes in.

    You are working in /Users/juliansambrano/GitHub/Primebeat_081426, a git
    repository, on the branch that is checked out. Build one Lean module under the repo's module
    loop: block <id> of lean_stage3/design/<rung>.md, module
    lean_stage3/Stage3/<Module>.lean, and commit it through the pre-commit
    gate with its unit.

    Read, in this order and nothing else first: lean_stage3/LOOP.md,
    lean_stage3/TRAPS.md, the block <id> of lean_stage3/design/<rung>.md
    (the section heading and its lines, not the whole file), and PINS.md
    § Current. The statements the block composes are quoted under its
    Composes line; open a module only where the block says so. Then
    follow LOOP.md top to bottom, including the retrospective. LOOP.md and
    TRAPS.md are yours: a recipe edit or a new trap row is committed with
    the unit.

    Nobody is available to answer questions. A hypothesis the block does
    not list is recorded as an ASSUMED pin and named in the report. A size
    that does not close is a design failure: stop, say where, and report.
    Touch nothing outside what the loop names.

    Report in plain text: module and commit hash; errors_first with its
    root causes; checker runs before both passed; pre-commit refusals;
    TRAPS rows hit and rows added; every ASSUMED pin; every place the
    block or the loop was unclear or wrong.

The agent tier is Opus until a run says otherwise.

With builders in parallel, the orchestrator commits the block and its PINS entry before the
brief, when no builder has a staged index. Unit 0630: its pin sat in one added hunk with two
other builders' pins, `git add -p` could not split it, and the builder staged its lines by
writing index blobs by hand (`git hash-object`, `git update-index --cacheinfo`).
The git index is shared, so every writer (builders and the orchestrator) stages and commits
under a lock: `mkdir .git/stage-lock` in a wait loop, stage, commit, `rmdir .git/stage-lock`,
also on failure. Unit 0633: the orchestrator's commit 4cd1d679 swept up the builder's staged
unit under the orchestrator's message, and the builder had reset the orchestrator's lines out.

Relay variant (LOOP.md § 4b, from unit 0352): the first paragraph of the
brief ends with "under the relay of LOOP.md § 4b: stop after the first
build with the report it names and wait for the signal; a proof that does
not close on one try is a `sorry` with its goal in a comment, never a
second attempt." The report paragraph is replaced by § 4b's two reports.
The agent is spawned in the foreground and resumed with SendMessage, so
its context survives between the two passes.

## 3b. The foreman's pass

Between the builder's two reports the orchestrator opens the module,
replaces each `sorry` from the block's proof idea, builds with the § 4
command until clean, and signals. Then writes `unit.md` and `question.md`
(LOOP.md § 6), runs `check_prose_source.py`, `lab check` and
`check_lean_unit.py` in one call, commits in a separate call, and does the
retrospective from the two reports. The block's prose is the foreman's,
the counts are the builder's: never retype a count the builder reported;
read it from `values.tsv`.

## 4. The check, after the run

Read from the tree, never from the report: the commit is on `main`;
`check_lean_unit.py` passes on the agent's unit; the module is imported
and the package builds; the block's mark is PROVED naming the theorems;
`errors_first` and the ASSUMED pins are read from the unit and `PINS.md`.
Each ASSUMED pin is a line the block should have had: the block is edited
for the next run, and § 2 gains a line if the gap was structural. Report
to Julian: what was proved, the measures, and the next block.

## 5. Retrospective

One edit here per run, from the agent's report: what the block did not
say, what the brief made the agent read that it did not need. Bump
`version:`; commit with the block's PROVED mark.
