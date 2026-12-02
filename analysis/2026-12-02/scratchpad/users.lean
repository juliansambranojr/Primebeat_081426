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
  let targets : List Name := [`DirichletCharacter.LFunction_ne_zero_of_one_le_re,
    `DirichletCharacter.LFunction_ne_zero_of_re_eq_one, `riemannZeta_ne_zero_of_one_le_re,
    `DirichletCharacter.LFunction_apply_one_ne_zero, `DirichletCharacter.norm_LFunction_product_ge_one,
    `DirichletCharacter.norm_LSeries_product_ge_one]
  for t in targets do
    let mut users : Array Name := #[]
    for n in s.toList do
      if let some ci := env.find? n then
        if ci.getUsedConstantsAsSet.contains t then users := users.push n
    logInfo m!"{t} used directly by {users.size}: {users}"
