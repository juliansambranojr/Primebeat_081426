p = "lean_stage3/TRAPS.md"
s = open(p, encoding="utf-8").read()
anchor = "(unit 0632) |\n\n## Bench and gate traps"
assert s.count(anchor) == 1
row = ("(unit 0632) |\n"
"| 153 | `unsolved goals` at the `ring` after `congr_deriv` on a `const_cpow` derivative, one side printing `↑y ^ (-id) x` and the other `↑y ^ (-x)` | "
"`(hasDerivAt_id x).neg` builds the Pi negation `-id`, and `.const_cpow` carries `(-id) x` unreduced, so `ring` reads it as an atom apart from `-x` (the family of rows 43, 82, 95) | "
"state the inner derivative as a typed `have h1 : HasDerivAt (fun z : ℂ => -z) (-1) x := (hasDerivAt_id x).neg`, then `h1.const_cpow`, as `LandauTaylor.mellinLog_hasDerivAt` does (unit 0634) |\n\n## Bench and gate traps")
s = s.replace(anchor, row)
open(p, "w", encoding="utf-8").write(s)
