/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Optimization.Cone.Defs

/-!
# Certificates: bounds of linear, second-order cone and semidefinite programs (`cone-program`)

Reads a cone program with a dual point (a lower bound), a primal point (an upper bound) or a dual
ray (no feasible point), and checks them with exact fractions
(`Englib.Core.Optimization.Cone`). The solver gives vectors only: the factorisations that show
matrices to be positive semidefinite are computed here, and it is their check that counts.

## Main definitions

* `Cert.ConeLit`: the raw, untrusted schema.
* `Cert.VerifiedCone`: the program with a **proof** of each claimed bound.
* `Cert.verifyCone`, `Cert.verifyConeJson`.

## Main statements

* `Cert.VerifiedCone.lower_sound` and its companions (in `Cone/Meaning`).

## Tags

certificate, semidefinite programming, second-order cone, linear programming, duality
-/

@[expose] public section

open Englib.Run Englib.ConeProgram

namespace Englib.Cert

/-- One factor of the cone. -/
structure ConeFactorLit where
  /-- `"nonneg"`, `"soc"` or `"psd"`. -/
  type : String
  /-- The number of coordinates; for `"psd"`, the size of the matrix. -/
  size : Nat
  deriving FromJson, ToJson, Repr

/-- One equation. -/
structure ConeRowLit where
  /-- The coefficients, as `[coordinate, value]`. -/
  coefficients : Array (Nat × RatLit)
  /-- The right-hand side. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ConeLit where
  /-- Must be `"cone-program"`. -/
  kind : String
  /-- The factors of the cone, in the order of the coordinates. -/
  cones : Array ConeFactorLit
  /-- The cost, one value per coordinate. -/
  cost : Array RatLit
  /-- The equations. -/
  rows : Array ConeRowLit
  /-- A dual point, one value per equation. -/
  dual : Option (Array RatLit) := none
  /-- The lower bound that the dual point shows. -/
  lower : Option RatLit := none
  /-- A primal point, one value per coordinate. -/
  point : Option (Array RatLit) := none
  /-- The upper bound that the point shows. -/
  upper : Option RatLit := none
  /-- A dual ray, which shows that no point is feasible. -/
  ray : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- The largest matrix size read. Larger programs need a sparse method. -/
def coneMaxPsd : Nat := 200

/-- A square-root-free factorisation of the `d × d` block of `s` at `o`, for a positive
semidefinite block. Untrusted: `Cone.holds` compares the product with the block. -/
def factorise (s : Nat → Rat) (o d : Nat) : Factor := Id.run do
  let mut L : Array (Array Rat) := Array.replicate d (Array.replicate d 0)
  let mut D : Array Rat := Array.replicate d 0
  for k in [0:d] do
    let mut dk := s (o + k * d + k)
    for m in [0:k] do
      dk := dk - (L.getD k #[]).getD m 0 * (L.getD k #[]).getD m 0 * D.getD m 0
    D := D.set! k dk
    L := L.modify k (·.set! k 1)
    unless dk = 0 do
      for i in [k + 1:d] do
        let mut v := s (o + i * d + k)
        for m in [0:k] do
          v := v - (L.getD i #[]).getD m 0 * (L.getD k #[]).getD m 0 * D.getD m 0
        L := L.modify i (·.set! k (v / dk))
  return ⟨fun i k => (L.getD i #[]).getD k 0, fun k => D.getD k 0⟩

/-- The factorisations of the matrix blocks of `s`, in order. -/
def factoriseAll (s : Nat → Rat) : List Cone → Nat → List Factor
  | [], _ => []
  | c :: cs, o =>
    match c with
    | .psd d => factorise s o d :: factoriseAll s cs (o + c.dim)
    | _ => factoriseAll s cs (o + c.dim)

/-- The first factor of the cone that `s` is not in. -/
def firstOutside (s : Nat → Rat) : List Cone → Nat → Nat → Option Nat
  | [], _, _ => none
  | c :: cs, o, i =>
    let f := match c with | .psd d => factorise s o d | _ => ⟨fun _ _ => 0, fun _ => 0⟩
    if c.holds s o f then firstOutside s cs (o + c.dim) (i + 1) else some i

/-- A proved lower bound: the bound, the dual point and the factorisations. -/
structure ConeLower (P : Program) where
  /-- The bound. -/
  bound : Rat
  /-- The dual point. -/
  y : List Rat
  /-- The factorisations. -/
  fs : List Factor
  /-- **Proof** that the dual point shows the bound. -/
  ok : P.lowerOk y fs bound = true

/-- A proved upper bound. -/
structure ConeUpper (P : Program) where
  /-- The bound. -/
  bound : Rat
  /-- The point. -/
  x : Array Rat
  /-- The factorisations. -/
  fs : List Factor
  /-- **Proof** that the point is feasible and costs at most the bound. -/
  ok : P.upperOk x fs bound = true

/-- A proof that nothing is feasible. -/
structure ConeNone (P : Program) where
  /-- The dual ray. -/
  y : List Rat
  /-- The factorisations. -/
  fs : List Factor
  /-- **Proof** that the ray shows it. -/
  ok : P.infeasibleOk y fs = true

/-- A verified cone program. -/
structure VerifiedCone where
  /-- The program. -/
  program : Program
  /-- **Proof** that the coordinates fit. -/
  fits : program.inRange = true
  /-- The lower bound, if claimed. -/
  lower : Option (ConeLower program)
  /-- The upper bound, if claimed. -/
  upper : Option (ConeUpper program)
  /-- Infeasibility, if claimed. -/
  none_ : Option (ConeNone program)

/-- A vector of `n` fractions. -/
def parseConeVector (name : String) (v : Array RatLit) (n : Nat) : Except String (Array Rat) := do
  checkVector name v n
  pure (v.map RatLit.toRat)

/-- The slack of `y` from `start`, with its factorisations, and the reason if it is outside the
cones. -/
def coneSlack (P : Program) (start : Array Rat) (y : List Rat) (what : String) :
    Except String (List Factor) := do
  let s := slackFrom start P.rows y
  let v := fun j => s.getD j 0
  if let some i := firstOutside v P.cones 0 0 then
    throw s!"{what} is outside cone {i} (matrices must be symmetric and positive semidefinite)"
  pure (factoriseAll v P.cones 0)

/-- Validate a raw certificate, naming the first condition that fails. -/
def verifyCone (c : ConeLit) : Except String VerifiedCone := do
  unless c.kind = "cone-program" do throw s!"kind: expected \"cone-program\", got \"{c.kind}\""
  let cones ← c.cones.toList.mapM fun f => do
    match f.type with
    | "nonneg" => pure (Cone.nonneg f.size)
    | "soc" =>
      if f.size = 0 then throw "cones: a second-order cone needs at least one coordinate"
      pure (Cone.soc f.size)
    | "psd" =>
      if coneMaxPsd < f.size then throw s!"cones: matrices above size {coneMaxPsd} are not read"
      pure (Cone.psd f.size)
    | t => throw s!"cones: type must be nonneg, soc or psd, got \"{t}\""
  let n := dimAll cones
  let cost ← parseConeVector "cost" c.cost n
  let rows ← c.rows.toList.zipIdx.mapM fun (r, i) => do
    if r.value.den = 0 then throw s!"rows[{i}]: zero denominator"
    let terms ← r.coefficients.toList.mapM fun (j, v) => do
      unless j < n do throw s!"rows[{i}]: coordinate {j} does not exist"
      if v.den = 0 then throw s!"rows[{i}]: zero denominator"
      pure (j, v.toRat)
    pure (terms, r.value.toRat)
  let P : Program := { cones, c := cost, rows }
  let fits : PLift (P.inRange = true) ←
    if h : P.inRange = true then pure ⟨h⟩ else throw "the coordinates do not fit"
  let bound (name : String) (b : RatLit) : Except String Rat := do
    if b.den = 0 then throw s!"{name}: zero denominator"
    pure b.toRat
  let lower : Option (ConeLower P) ← match c.dual, c.lower with
    | none, none => pure none
    | some y, some b => do
      let y := (← parseConeVector "dual" y rows.length).toList
      let b ← bound "lower" b
      let fs ← coneSlack P P.c y "cost − Aᵀ·dual"
      if h : P.lowerOk y fs b = true then pure (some ⟨b, y, fs, h⟩)
      else throw s!"lower: the dual point shows {objective P.rows y}, not {b}"
    | _, _ => throw "dual and lower go together"
  let upper : Option (ConeUpper P) ← match c.point, c.upper with
    | none, none => pure none
    | some x, some b => do
      let x ← parseConeVector "point" x n
      let b ← bound "upper" b
      let v := fun j => x.getD j 0
      if let some i := (P.rows.zipIdx.find? fun (r, _) => !decide (dot v r.1 = r.2)) then
        throw s!"point: equation {i.2} gives {dot v i.1.1}, not {i.1.2}"
      if let some i := firstOutside v P.cones 0 0 then
        throw s!"point is outside cone {i}"
      let fs := factoriseAll v P.cones 0
      if h : P.upperOk x fs b = true then pure (some ⟨b, x, fs, h⟩)
      else throw s!"upper: the point costs more than {b}"
    | _, _ => throw "point and upper go together"
  let none_ : Option (ConeNone P) ← match c.ray with
    | none => pure none
    | some y => do
      let y := (← parseConeVector "ray" y rows.length).toList
      let fs ← coneSlack P (Array.replicate P.c.size 0) y "−Aᵀ·ray"
      if h : P.infeasibleOk y fs = true then pure (some ⟨y, fs, h⟩)
      else throw "ray: its value b·ray must be positive"
  if lower.isNone && upper.isNone && none_.isNone then throw "nothing is claimed"
  if none_.isSome && upper.isSome then throw "a feasible point and a ray of infeasibility"
  pure { program := P, fits := fits.down, lower, upper, none_ }

/-- Parse a JSON string and `verifyCone` it. -/
def verifyConeJson (s : String) : Except String VerifiedCone := do
  let j ← Json.parse s
  let c ← fromJson? (α := ConeLit) j
  verifyCone c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationCone

open Englib.Run Englib.Cert Englib.ConeProgram

/-- Checks `cone-program` certificates. -/
def checkCone : KindCheck := .custom fun kind contents report => do
  match verifyConeJson contents with
  | .ok W =>
    let sizes := s!"{dimAll W.program.cones} coordinates, {W.program.rows.length} equations"
    if W.none_.isSome then
      report true [("kind", kind), ("verdict", "infeasible"),
        ("coordinates", dimAll W.program.cones)] s!"  (infeasible: {sizes})"
    else
      let lo := (W.lower.map fun l => toString l.bound).getD "-inf"
      let up := (W.upper.map fun u => toString u.bound).getD "inf"
      report true [("kind", kind), ("verdict", "optimum-bounded"),
        ("coordinates", dimAll W.program.cones), ("lower", lo), ("upper", up)]
        s!"  (optimum-bounded: {lo} ≤ optimum ≤ {up}; {sizes})"
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cone-program", check := checkCone,
    help :=
      "  kind = cone-program: a linear, second-order cone or semidefinite program: bounds on\n" ++
      "                          the optimum, or no feasible point\n" }]

end Englib.Cert.Kinds.CoreOptimizationCone
