import TableClose
open Lean Elab Command

def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : List Name := [root]
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | n :: rest =>
      stack := rest
      if !seen.contains n then
        seen := seen.insert n
        if let some ci := env.find? n then
          for c in ci.getUsedConstantsAsSet do
            if !seen.contains c then stack := c :: stack
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let s := reach env `TableClose.rh_of_table_region
  let tgt := `DirichletCharacter.LFunction_ne_zero_of_one_le_re
  -- reverse edges inside the reached set, then everything that reaches tgt
  let mut rev : NameMap (Array Name) := {}
  for n in s.toList do
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        if s.contains c then rev := rev.insert c (((rev.get? c).getD #[]).push n)
  let mut cone : NameSet := {}
  let mut stack : List Name := [tgt]
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | n :: rest =>
      stack := rest
      if !cone.contains n then
        cone := cone.insert n
        for p in (rev.get? n).getD #[] do stack := p :: stack
  let mut counts : Std.HashMap String Nat := {}
  for n in cone.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => (env.header.moduleNames[idx.toNat]!).getRoot.toString
      | none => "this file"
    counts := counts.insert m (counts.getD m 0 + 1)
  logInfo m!"cone of {tgt}: {cone.size} constants; by package root: {counts.toList}"

