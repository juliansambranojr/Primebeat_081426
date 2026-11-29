/- Stub of LeanArchitect's two surface forms, so PrimeNumberTheoremAnd's files parse on this toolchain:
the `blueprint` attribute and the `blueprint_comment` command. Both carry blueprint text only; the stub
accepts them and does nothing, so no declaration or proof changes. -/
import Lean
open Lean Elab Command

syntax blueprintArg := "(" ident " := " (docComment <|> term) ")"
syntax (name := blueprint) "blueprint" (ppSpace str)? (ppSpace blueprintArg)* : attr

initialize registerBuiltinAttribute {
  name := `blueprint
  descr := "blueprint metadata (stub; ignored)"
  add := fun _ _ _ => pure () }

elab "blueprint_comment " docComment : command => pure ()
