/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity.Defs
public import Englib.Cert.Basic
public import Englib.Cert.Range.Required

/-!
# The range of validity of a certificate

A kind that rests on measured numbers (a friction, a coefficient of a correlation) may carry a
`validity` block:

```json
"validity": {"fields": ["speed", "slowing"],
             "tests": [{"speed": 8, "slowing": 4}, {"speed": 25, "slowing": 6}]}
```

`fields` names fields of the certificate itself; each test gives the value that each of them had
when the number was measured. A field may be a list of numbers (the coefficients of the surfaces
of a site): then every number of the list must lie in the span of the tests. The checker builds the
point of use from the certificate (nobody declares it) and requires it to lie in the hull of the
tests, `Validity.InHull`: for every field, between the lowest and the highest test, and every field
that a test records is given. Some kinds also need a condition that the certificate does not
contain, such as the temperature at which an equilibrium constant was measured: the block states
it in `conditions` (`{"temperature": 350}`), as the pump certificates do, and it is checked in the
same way; that the place of use really has this condition is evidence that stays with the person
who states it. The fields and conditions that `Englib.Cert.Range.required` lists for the kind must
all be named. Outside the range the certificate is refused, with the field and the span of the
tests.

The check is applied after the kind's own check has accepted the certificate, so it can only turn
an acceptance into a refusal. `Range.check_sound` (in `Englib.Cert.Range.Meaning`) says what an
accepted block means. A kind without a block is accepted as before, and `--require-range` refuses
it.

## Main definitions

* `Cert.Range.check`: the verdict on the block of a certificate: its note, or why it is refused.
-/

@[expose] public section

open Englib.Run Englib Validity

namespace Englib.Cert.Range

/-- The point of use or of a test, from a JSON object of fractions. -/
def point (j : Json) : Except String Point := do
  let o ← j.getObj?
  o.toArray.toList.mapM fun (k, v) => do
    let r ← RatLit.fromJson? v
    if r.den = 0 then throw s!"{k}: denominator 0"
    pure (k, r.toRat)

/-- Whether the point lies in the hull of the tests (`Validity.InHull`). -/
def inHullB (tests : List Point) (a : Point) : Bool := decide (InHull tests a)

/-- The values of the field `n` in the tests. -/
def values (tests : List Point) (n : String) : List Rat :=
  tests.flatMap fun t => t.filterMap fun x => if x.1 == n then some x.2 else none

/-- Why a point is not in the hull, naming the first parameter that is out. -/
def whyNot (tests : List Point) (a : Point) : String :=
  match a.find? fun x => !(decide (Between tests x.1 x.2)) with
  | some x =>
    match values tests x.1 with
    | [] => s!"no test records {x.1}"
    | v :: vs =>
      let lo := vs.foldl min v
      let hi := vs.foldl max v
      if x.2 < lo then
        s!"{x.1} = {showShort x.2} is below every test (the tests go from {showShort lo} to \
          {showShort hi})"
      else s!"{x.1} = {showShort x.2} is above every test (the tests go from {showShort lo} to \
        {showShort hi})"
  | none =>
    match tests.findSome? fun t => t.find? fun x => !(a.any (·.1 == x.1)) with
    | some x => s!"the fields do not include {x.1}, which the tests record"
    | none => "the block names no field"

/-- None of the names is repeated. -/
def noRepeat (names : List String) : Bool := names.eraseDups.length == names.length

/-- **The verdict on the `validity` block of a certificate of the kind `kind`.** `j` is the whole
certificate. `none` when it has no block (and `require` is false); a note when the point of use lies
in the range of the tests; an error otherwise. -/
def check (kind : String) (j : Json) (require : Bool) : Except String (Option String) := do
  let (needs, needsC) := (required.lookup kind).getD ([], [])
  match j.getObjVal? "validity" with
  | .error _ =>
    if require && !needs.isEmpty then
      throw s!"no range of validity: the certificate needs a validity block with the fields \
        {", ".intercalate (needs ++ needsC)}"
    else pure none
  | .ok v =>
    if needs.isEmpty then throw s!"the kind {kind} has no range of validity"
    let names ← (← v.getObjVal? "fields").getArr?.bind (·.toList.mapM Json.getStr?)
    let rows ← (← v.getObjVal? "tests").getArr?
    let tests ← rows.toList.mapM point
    unless noRepeat names do throw "validity: a field is named twice"
    if let some f := needs.find? fun f => !names.contains f then
      throw s!"validity: the fields must include {f} (the kind needs {", ".intercalate needs})"
    let conditions ← match v.getObjVal? "conditions" with
      | .ok c => point c
      | .error _ => pure []
    if let some c := needsC.find? fun c => !conditions.any (·.1 == c) then
      throw s!"validity: the conditions must include {c} (the kind needs         {", ".intercalate needsC})"
    unless noRepeat (conditions.map (·.1) ++ names) do
      throw "validity: a name is used twice among the fields and the conditions"
    let rows ← names.mapM fun n => do
      let x ← j.getObjVal? n
      let items ← match x.getArr? with
        | .ok xs => pure xs.toList
        | .error _ => pure [x]
      items.mapM fun item => do
        let r ← (RatLit.fromJson? item).mapError fun e => s!"validity: the field {n}: {e}"
        if r.den = 0 then throw s!"{n}: denominator 0"
        pure (n, r.toRat)
    let a := rows.flatten ++ conditions
    if inHullB tests a then
      pure (some s!"inside the range of {tests.length} tests: \
        {", ".intercalate (names ++ conditions.map (·.1))}")
    else throw s!"outside the range of the tests: {whyNot tests a}"

end Englib.Cert.Range
