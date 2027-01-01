/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Probability.Sobol.Defs

/-!
# Certificates: which inputs of a polynomial model matter (`sobol-indices`)

Computes the mean, the variance and the Sobol' indices of a polynomial model whose inputs are
independent and uniform on given ranges, with exact fractions
(`Englib.Core.Probability.Sobol`), and checks the claims: an input explains at least a share of
the variance, or, with everything it does together with others, at most a share (so that it can be
fixed).

## Main definitions

* `Cert.SobolLit`: the raw, untrusted schema.
* `Cert.VerifiedSobol`: the model and the claims with a **proof** that they hold.
* `Cert.verifySobol`, `Cert.verifySobolJson`.

## Main statements

* `Cert.VerifiedSobol.sound` (in `Sobol/Meaning`).

## Tags

certificate, sensitivity analysis, Sobol index, uncertainty quantification
-/

@[expose] public section

open Englib.Run Englib.Sobol

namespace Englib.Cert

/-- The range of one input. -/
structure SobolInputLit where
  /-- The name, used in messages. -/
  name : Option String := none
  /-- The smallest value. -/
  lower : RatLit
  /-- The largest value. -/
  upper : RatLit
  deriving FromJson, ToJson, Repr

/-- One term of the model. -/
structure SobolTermLit where
  /-- The coefficient. -/
  c : RatLit
  /-- The exponents, one per input. -/
  e : Array Nat
  deriving FromJson, ToJson, Repr

/-- The claim about one input. -/
structure SobolIndexLit where
  /-- The input, counted from 0. -/
  input : Nat
  /-- Its first-order index is at least this. -/
  firstAtLeast : Option RatLit := none
  /-- Its total index is at most this. -/
  totalAtMost : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure SobolLit where
  /-- Must be `"sobol-indices"`. -/
  kind : String
  /-- The inputs. -/
  inputs : Array SobolInputLit
  /-- The model. -/
  model : Array SobolTermLit
  /-- The claims about inputs. -/
  indices : Array SobolIndexLit
  deriving FromJson, ToJson, Repr

/-- The largest number of inputs read. -/
def sobolMaxInputs : Nat := 100

/-- The largest number of terms read. -/
def sobolMaxTerms : Nat := 500

/-- The largest number of inputs used, counted over all terms: the work grows with the square of
this. -/
def sobolMaxUses : Nat := 2000

/-- The largest exponent read. -/
def sobolMaxExponent : Nat := 50

/-- A claim about one input. -/
structure SobolClaim where
  /-- The input. -/
  input : Nat
  /-- The claimed lower bound on the first-order index. -/
  first : Option Rat
  /-- The claimed upper bound on the total index. -/
  total : Option Rat

/-- Does the claim hold, given the variance `v`? -/
def SobolClaim.ok (n : Nat) (u : Nat → Input) (f : Model) (v : Rat) (c : SobolClaim) : Bool :=
  decide (c.input < n) &&
    (match c.first with
      | none => true
      | some a => decide (a ≤ explained n u f (fun j => j == c.input) / v)) &&
    (match c.total with
      | none => true
      | some b => decide (1 - explained n u f (fun j => j != c.input) / v ≤ b))

/-- A verified certificate. -/
structure VerifiedSobol where
  /-- The number of inputs. -/
  n : Nat
  /-- The inputs. -/
  u : Nat → Input
  /-- The model. -/
  f : Model
  /-- The claims. -/
  claims : List SobolClaim
  /-- **Proof** that every range is a range. -/
  ranges : ∀ i < n, (u i).lo < (u i).hi
  /-- **Proof** that the variance is positive. -/
  varies : 0 < variance n u f
  /-- **Proof** that the claims hold. -/
  valid : ∀ c ∈ claims, c.ok n u f (variance n u f) = true

/-- Validate a raw certificate, naming the first claim that fails. -/
def verifySobol (c : SobolLit) : Except String VerifiedSobol := do
  unless c.kind = "sobol-indices" do throw s!"kind: expected \"sobol-indices\", got \"{c.kind}\""
  let n := c.inputs.size
  if n = 0 then throw "inputs: at least one is needed"
  if sobolMaxInputs < n then throw s!"inputs: at most {sobolMaxInputs} are read"
  if sobolMaxTerms < c.model.size then throw s!"model: at most {sobolMaxTerms} terms are read"
  if c.indices.isEmpty then throw "indices: nothing is claimed"
  let inputs ← c.inputs.toList.zipIdx.mapM fun (x, i) => do
    if x.lower.den = 0 || x.upper.den = 0 then throw s!"inputs[{i}]: zero denominator"
    unless decide (x.lower.toRat < x.upper.toRat) do
      throw s!"inputs[{i}]: lower must be below upper"
    pure ({ lo := x.lower.toRat, hi := x.upper.toRat } : Input)
  let arr := inputs.toArray
  let u : Nat → Input := fun i => arr.getD i ⟨0, 1⟩
  let f : Model ← c.model.toList.zipIdx.mapM fun (t, i) => do
    if t.c.den = 0 then throw s!"model[{i}]: zero denominator"
    unless t.e.size = n do throw s!"model[{i}]: {n} exponents are needed"
    if t.e.any (sobolMaxExponent < ·) then
      throw s!"model[{i}]: exponents above {sobolMaxExponent} are not read"
    pure (t.c.toRat, t.e.toList)
  if sobolMaxUses < (f.map fun t => t.2.countP (· != 0)).sum then
    throw s!"model: at most {sobolMaxUses} uses of inputs by terms are read"
  let ranges : PLift (∀ i < n, (u i).lo < (u i).hi) ←
    if h : (List.range n).all (fun i => decide ((u i).lo < (u i).hi)) = true then
      pure ⟨fun i hi => of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))⟩
    else throw "inputs: lower must be below upper"
  let v := variance n u f
  let varies : PLift (0 < variance n u f) ←
    if h : 0 < v then pure ⟨h⟩
    else throw "model: its variance is 0, so no input explains any of it"
  let claims : List {x : SobolClaim // x.ok n u f v = true} ←
    c.indices.toList.zipIdx.mapM fun (x, i) => do
      unless x.input < n do throw s!"indices[{i}]: input {x.input} does not exist"
      if x.firstAtLeast.isNone && x.totalAtMost.isNone then
        throw s!"indices[{i}]: nothing is claimed"
      let read (b : Option RatLit) : Except String (Option Rat) :=
        match b with
        | none => pure none
        | some b =>
          if b.den = 0 then throw s!"indices[{i}]: zero denominator" else pure (some b.toRat)
      let claim : SobolClaim :=
        { input := x.input, first := ← read x.firstAtLeast, total := ← read x.totalAtMost }
      if h : claim.ok n u f v = true then pure ⟨claim, h⟩
      else
        if let some a := claim.first then
          let s := explained n u f (fun j => j == x.input) / v
          if s < a then throw s!"indices[{i}]: the first-order index is {s}, below {a}"
        let t := 1 - explained n u f (fun j => j != x.input) / v
        throw s!"indices[{i}]: the total index is {t}, above {claim.total.getD 0}"
  pure ⟨n, u, f, claims.map (·.val), ranges.down, varies.down, fun c hc => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    exact d.property⟩

/-- Parse a JSON string and `verifySobol` it. -/
def verifySobolJson (s : String) : Except String VerifiedSobol := do
  let j ← Json.parse s
  let c ← fromJson? (α := SobolLit) j
  verifySobol c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreProbabilitySobol

open Englib.Run Englib.Cert Englib.Sobol

/-- Checks `sobol-indices` certificates. -/
def checkSobol : KindCheck := .custom fun kind contents report => do
  match verifySobolJson contents with
  | .ok W =>
    report true [("kind", kind), ("verdict", "sensitivity-bounded"), ("inputs", W.n),
      ("mean", toString (mean W.n W.u W.f))]
      (s!"  (sensitivity-bounded: {W.claims.length} inputs with claims, of {W.n}; " ++
        "independent uniform inputs and the polynomial as written)")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sobol-indices", check := checkSobol,
    help :=
      "  kind = sobol-indices: how much of the variance of a polynomial model each uncertain\n" ++
      "                          input explains (independent uniform inputs)\n" }]

end Englib.Cert.Kinds.CoreProbabilitySobol
