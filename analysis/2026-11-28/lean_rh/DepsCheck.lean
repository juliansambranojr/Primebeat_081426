/- Which named constants does a theorem reach? Walks every constant used by the proof term and
the types, transitively, and prints `reached` or `not reached` for each name in `probes`. -/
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

def probes : List Name :=
  [`New.eventually_norm_logDeriv_entireL_le,
   `New.norm_logDeriv_entireL_le,
   `New.pow_three_le_mul_norm_regularL_pow,
   `DirichletCharacter.norm_LSeries_product_ge_one,
   `TableRegion.product_ge_one,
   `TableRegion.exp_LSeries_w,
   `TableRegion.Copy.region,
   `TableZeta.principal_bound,
   `New.eventually_abs_primeRemainder_le,
   `New.eventually_primeRemainder_le_mul_rpow,
   `New.IsPolar.landau,
   `TableLandauLemma.landau_extend,
   `New.eventually_abs_le_inv_pow_of_transform,
   `New.Data.primeRemainder_le,
   `MediumPNT,
   `Chebyshev.psi_le_const_mul_self,
   `New.grh]

def pathTo (env : Environment) (root target : Name) : List Name := Id.run do
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  let mut found := false
  while i < queue.size && !found do
    let n := queue[i]!
    i := i + 1
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then
          seen := seen.insert c
          parent := parent.insert c n
          queue := queue.push c
          if c == target then found := true
  if !found then return []
  let mut path : List Name := [target]
  let mut cur := target
  let mut fuel := 10000
  while cur != root && fuel > 0 do
    fuel := fuel - 1
    match parent.find? cur with
    | some p => path := p :: path; cur := p
    | none => fuel := 0
  return path

#eval show CommandElabM Unit from do
  let env ← getEnv
  for tgt in [`New.norm_logDeriv_entireL_le, `DirichletCharacter.norm_LSeries_product_ge_one,
      `Chebyshev.psi_le_const_mul_self] do
    let p := pathTo env `TableClose.rh_of_table_region tgt
    logInfo m!"{tgt}:\n  {p}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let s := reach env `TableClose.rh_of_table_region
  logInfo m!"constants reached: {s.size}"
  for n in probes do
    let present := (env.find? n).isSome
    logInfo m!"{n}: {if !present then "absent" else if s.contains n then "reached" else "not reached"}"
