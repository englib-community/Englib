import Englib

/-!
Prints, as JSON, the fields of every raw certificate structure (`Englib.Cert.*Lit` and
`Englib.Cert.*Cert`): the names
the JSON reader accepts. `scripts/schemas.py --check` compares them with the JSON Schemas.
-/

open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array Json := #[]
  for (n, _) in env.constants.toList do
    unless isStructure env n do continue
    let s := n.toString
    unless s.startsWith "Englib.Cert." && (s.endsWith "Lit" || s.endsWith "Cert") do continue
    let fs := getStructureFieldsFlattened env n (includeSubobjectFields := false)
    out := out.push (Json.mkObj [("name", Json.str s),
      ("fields", Json.arr (fs.map fun f => Json.str f.toString))])
  IO.println (Json.arr out).compress
