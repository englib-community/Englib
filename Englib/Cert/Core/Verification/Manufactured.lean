/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Verification
public import Englib.Core.Verification.Manufactured.Defs

/-!
# Manufactured-solution certificates (JSON)

A `manufactured-solution` certificate is the record of a code verification by the method of
manufactured solutions (`Englib.Core.Verification.Manufactured`): a linear differential operator
`L = Σ a_k(x) D^{α_k}` with polynomial coefficients, a polynomial solution `u`, and the source
term `f` given to the code. The checker differentiates `u` itself, applies `L` and compares
`L u` with `f` coefficient by coefficient, so a source term with a mistake is refused: the
producer cannot manufacture the wrong problem.

```json
{ "kind": "manufactured-solution", "variables": ["x", "t"],
  "operator": [ { "coefficient": [ { "c": 1, "e": [] } ], "derivative": [0, 1] },
                { "coefficient": [ { "c": -1, "e": [] } ], "derivative": [2, 0] } ],
  "solution": [ { "c": 1, "e": [2, 1] } ],
  "source": [ { "c": 1, "e": [2] }, { "c": -2, "e": [0, 1] } ],
  "box": { "lower": [0, 0], "upper": [1, 1] },
  "boundary": [ { "axis": 0, "side": "lower", "condition": "dirichlet", "value": [] } ],
  "convergence": [ { "formalOrder": 2, "tolerance": 0.1, "levels": [...] } ] }
```

Optional parts: boundary data on faces of a box (`"dirichlet"`: `u = g`; `"neumann"`:
`∂u/∂n = g` with the outward normal; `"robin"`: `alpha · u + beta · ∂u/∂n = g`), each checked
as an identity of polynomials on the plane of the face; and mesh studies of the code's errors
against `u`, each checked as an `order-of-accuracy` certificate
(`Englib.Cert.verifyOrderOfAccuracy`).

## Main definitions

* `Cert.ManufacturedSolutionLit`: the raw, untrusted schema.
* `Cert.VerifiedManufacturedSolution`: the operator, the polynomials, the faces and the
  studies, with the proofs of the checks.
* `Cert.verifyManufacturedSolution`, `Cert.verifyManufacturedSolutionJson`.

## Main statements

In `Englib.Cert.Core.Verification.Manufactured.Meaning`:
`Cert.VerifiedManufacturedSolution.solves_eq` (**`(L u)(x) = f(x)` at every real point**),
`Cert.VerifiedManufacturedSolution.boundary_eq` and
`Cert.VerifiedManufacturedSolution.order_mem`.

## Implementation notes

The checker proves facts about the polynomials of the certificate. It does not see the code:
that the code was run with this source and these boundary data, and that the errors of the
studies are its errors against `u`, is trusted. The comparison of coefficients is quadratic in
the number of terms of `L u`, which stays small for the polynomials used as manufactured
solutions.

## Tags

certificate, JSON, code verification, method of manufactured solutions, source term
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.MvPoly Englib.Verification Englib.Verification.Manufactured

/-- One term of a polynomial of a `manufactured-solution` certificate: the coefficient `c`
times `x₀^e₀ x₁^e₁ ⋯`. -/
structure MmsTermLit where
  /-- The coefficient. -/
  c : RatLit
  /-- The exponents, variable `0` first (missing ones are `0`). -/
  e : Array Nat
  deriving FromJson, ToJson, Repr

/-- One term `a(x) D^α` of the operator. -/
structure MmsOpTermLit where
  /-- The coefficient polynomial `a`. -/
  coefficient : Array MmsTermLit
  /-- The orders of derivation `α`, variable `0` first (missing ones are `0`). -/
  derivative : Array Nat
  deriving FromJson, ToJson, Repr

/-- The box of the boundary conditions: one range per variable. -/
structure MmsBoxLit where
  /-- The lower end of each variable. -/
  lower : Array RatLit
  /-- The upper end of each variable. -/
  upper : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A boundary condition on one face of the box. -/
structure MmsFaceLit where
  /-- The variable that is constant on the face. -/
  axis : Nat
  /-- `"lower"` or `"upper"`: which end of that variable. -/
  side : String
  /-- `"dirichlet"` (`u = g`), `"neumann"` (`∂u/∂n = g`, outward normal) or `"robin"`
  (`alpha · u + beta · ∂u/∂n = g`). -/
  condition : String
  /-- The data `g` given to the code. -/
  value : Array MmsTermLit
  /-- The factor of `u` (`"robin"` only). -/
  alpha : Option RatLit := none
  /-- The factor of `∂u/∂n` (`"robin"` only). -/
  beta : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A mesh study of the code against the manufactured solution: the fields of an
`order-of-accuracy` certificate, without `kind`. -/
structure MmsStudyLit where
  /-- Formal order of the scheme. -/
  formalOrder : RatLit
  /-- Largest accepted difference between observed and formal order. -/
  tolerance : RatLit
  /-- The meshes, coarse to fine. -/
  levels : Array OrderLevelLit
  /-- What the error measures (for the report). -/
  quantity : Option String := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `manufactured-solution` certificate. -/
structure ManufacturedSolutionLit where
  /-- Must be `"manufactured-solution"`. -/
  kind : String
  /-- The names of the variables `x₀, x₁, …` (space, then time if any). -/
  variables : Array String
  /-- The terms of the operator `L`. -/
  operator : Array MmsOpTermLit
  /-- The manufactured solution `u`. -/
  solution : Array MmsTermLit
  /-- The source term `f` given to the code. -/
  source : Array MmsTermLit
  /-- The box whose faces carry the boundary conditions. -/
  box : Option MmsBoxLit := none
  /-- The boundary conditions given to the code. -/
  boundary : Option (Array MmsFaceLit) := none
  /-- Mesh studies of the code's error against `u`. -/
  convergence : Option (Array MmsStudyLit) := none
  /-- The equation in words (for the report). -/
  equation : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `manufactured-solution` certificate. -/
structure VerifiedManufacturedSolution where
  /-- The names of the variables. -/
  names : Array String
  /-- The operator. -/
  L : Operator
  /-- The manufactured solution. -/
  u : MvPoly
  /-- The source term. -/
  f : MvPoly
  /-- The boundary conditions. -/
  faces : List Face
  /-- The mesh studies. -/
  studies : List VerifiedOrderOfAccuracy
  /-- **Proof** that `L u` and `f` have the same coefficients. -/
  solves : Solves L u f
  /-- **Proof** that every boundary condition holds on its face. -/
  boundary : ∀ F ∈ faces, F.Holds u

/-- A monomial as text with the names of the variables: `x^2·t`, or `1`. -/
def mmsMonoText (names : Array String) (e : List Nat) : String :=
  let parts := (e.zipIdx.filter (·.1 ≠ 0)).map fun (k, i) =>
    let v := names.getD i s!"x{i}"
    if k = 1 then v else s!"{v}^{k}"
  if parts.isEmpty then "1" else "·".intercalate parts

/-- The first monomial whose coefficients differ in `p` and `q`, with both coefficients. -/
def mmsMismatch (p q : MvPoly) : Option (List Nat × Rat × Rat) :=
  ((keys p ++ keys q).find? fun e => coeff p e != coeff q e).map
    fun e => (e, coeff p e, coeff q e)

/-- The largest exponent and the largest order of a derivative that the checker takes: a limit
of the program, not of the method. The time of the check grows with both numbers, which a short
certificate can write as large as it likes; a manufactured solution needs a few units. -/
def mmsMaxOrder : Nat := 1000

/-- Refuse the exponents or orders `e` of `name` if one is above `mmsMaxOrder`. -/
def mmsCheckOrders (name : String) (e : Array Nat) : Except String Unit := do
  for k in e do
    unless k ≤ mmsMaxOrder do throw s!"{name}: {k} is above {mmsMaxOrder}, the largest taken"

/-- Parse the polynomial `name` in `n` variables. -/
def mmsPoly (name : String) (n : Nat) (a : Array MmsTermLit) : Except String MvPoly := do
  for t in a, k in [0:a.size] do
    if t.c.den = 0 then throw s!"{name}[{k}].c: zero denominator"
    unless t.e.size ≤ n do
      throw s!"{name}[{k}].e: {t.e.size} exponents for {n} variables"
    mmsCheckOrders s!"{name}[{k}].e" t.e
  pure (a.toList.map fun t => (t.c.toRat, t.e.toList))

/-- The total degree of a polynomial as written (terms with a zero coefficient left out), for
messages. -/
def mmsDegree (p : MvPoly) : Nat :=
  ((p.filter fun t => t.1 != 0).map fun t => t.2.sum).foldr max 0

/-- Parse the boundary condition `k` on a face of the box. -/
def mmsFace (n : Nat) (lower upper : Array Rat) (k : Nat) (b : MmsFaceLit) :
    Except String Face := do
  let name := s!"boundary[{k}]"
  unless b.axis < n do throw s!"{name}.axis: {b.axis} is not a variable (there are {n})"
  let (c, normal) ← match b.side with
    | "lower" => pure (lower.getD b.axis 0, (-1 : Rat))
    | "upper" => pure (upper.getD b.axis 0, (1 : Rat))
    | s => throw s!"{name}.side: \"{s}\" is unknown; use \"lower\" or \"upper\""
  let g ← mmsPoly s!"{name}.value" n b.value
  let (alpha, beta) ← match b.condition, b.alpha, b.beta with
    | "dirichlet", none, none => pure ((1 : Rat), (0 : Rat))
    | "neumann", none, none => pure ((0 : Rat), (1 : Rat))
    | "robin", some a, some c =>
      if a.den = 0 || c.den = 0 then throw s!"{name}: alpha, beta: zero denominator"
      else if a.toRat = 0 && c.toRat = 0 then
        throw s!"{name}: alpha and beta are both 0: no condition"
      else pure (a.toRat, c.toRat)
    | "robin", _, _ => throw s!"{name}: a \"robin\" condition needs alpha and beta"
    | "dirichlet", _, _ | "neumann", _, _ =>
      throw s!"{name}: alpha and beta belong to a \"robin\" condition only"
    | s, _, _ =>
      throw s!"{name}.condition: \"{s}\" is unknown; use \"dirichlet\", \"neumann\" or \"robin\""
  pure { i := b.axis, c := c, normal := normal, alpha := alpha, beta := beta, g := g }

/-- Validate a raw `manufactured-solution` certificate, naming the first check that fails. -/
def verifyManufacturedSolution (cert : ManufacturedSolutionLit) :
    Except String VerifiedManufacturedSolution := do
  unless cert.kind = "manufactured-solution" do
    throw s!"kind: expected \"manufactured-solution\", got \"{cert.kind}\""
  let names := cert.variables
  let n := names.size
  unless 0 < n do throw "variables: at least one variable needed"
  for v in names, i in [0:n] do
    if v.isEmpty then throw s!"variables[{i}]: empty name"
    if (names.toList.take i).contains v then throw s!"variables[{i}]: \"{v}\" is named twice"
  let u ← mmsPoly "solution" n cert.solution
  let f ← mmsPoly "source" n cert.source
  unless 0 < cert.operator.size do throw "operator: at least one term needed"
  let mut terms : Array OpTerm := #[]
  for t in cert.operator, k in [0:cert.operator.size] do
    unless t.derivative.size ≤ n do
      throw s!"operator[{k}].derivative: {t.derivative.size} orders for {n} variables"
    mmsCheckOrders s!"operator[{k}].derivative" t.derivative
    let a ← mmsPoly s!"operator[{k}].coefficient" n t.coefficient
    terms := terms.push (a, t.derivative.toList)
  let L : Operator := terms.toList
  if hs : Solves L u f then
    -- the boundary conditions
    let bs := cert.boundary.getD #[]
    let mut faces : Array Face := #[]
    let mut lower : Array Rat := #[]
    let mut upper : Array Rat := #[]
    if let some box := cert.box then
      checkVector "box.lower" box.lower n
      checkVector "box.upper" box.upper n
      lower := box.lower.map (·.toRat)
      upper := box.upper.map (·.toRat)
      for i in [0:n] do
        unless decide (lower.getD i 0 < upper.getD i 0) do
          throw s!"box: lower[{i}] must be below upper[{i}]"
    else if 0 < bs.size then
      throw "box: needed for the boundary conditions (the ranges of the variables)"
    for b in bs, k in [0:bs.size] do
      let F ← mmsFace n lower upper k b
      unless decide (F.Holds u) do
        let what := match b.condition with
          | "dirichlet" => "u"
          | "neumann" => "the outward normal derivative of u"
          | _ => "alpha·u + beta·∂u/∂n"
        let where_ := s!"{names.getD F.i ""} = {F.c}"
        match mmsMismatch (restrict F.i F.c (F.lhs u)) (restrict F.i F.c F.g) with
        | some (e, a, c) =>
          throw s!"boundary[{k}].value: on the face {where_}, {what} differs from the value \
            given: the coefficient of {mmsMonoText names e} is {a} from the solution and {c} \
            in the value"
        | none => throw s!"boundary[{k}].value: on the face {where_}, {what} differs from \
            the value given"
      faces := faces.push F
    -- the mesh studies
    let ss := cert.convergence.getD #[]
    let mut studies : Array VerifiedOrderOfAccuracy := #[]
    for s in ss, k in [0:ss.size] do
      let study : OrderOfAccuracyLit := ⟨"order-of-accuracy", s.formalOrder, s.tolerance,
        s.levels, s.quantity⟩
      match verifyOrderOfAccuracy study with
      | .ok V => studies := studies.push V
      | .error e => throw s!"convergence[{k}]: {e}"
    if hb : ∀ F ∈ faces.toList, F.Holds u then
      pure { names := names, L := L, u := u, f := f, faces := faces.toList,
             studies := studies.toList, solves := hs, boundary := hb }
    else throw "boundary: a condition does not hold"
  else
    match mmsMismatch (apply L u) f with
    | some (e, a, c) =>
      throw s!"source: it is not L u: the coefficient of {mmsMonoText names e} is {a} in L u \
        (computed from the solution) and {c} in the source. With this source the code solves \
        another problem"
    | none => throw "source: it is not L u"

/-- `verifyManufacturedSolution` of a certificate's JSON value. -/
def verifyManufacturedSolutionOfJson (j : Json) :
    Except String VerifiedManufacturedSolution := do
  let cert ← fromJson? (α := ManufacturedSolutionLit) j
  verifyManufacturedSolution cert

/-- Parse a JSON string and `verifyManufacturedSolution` it. -/
def verifyManufacturedSolutionJson (s : String) :
    Except String VerifiedManufacturedSolution := do
  let j ← Json.parse s
  verifyManufacturedSolutionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreVerificationManufactured

open Englib.Run Englib.Cert Englib.Verification

/-- Checks `manufactured-solution` certificates. -/
def checkManufacturedSolution : KindCheck := .json fun j => do
  let V ← verifyManufacturedSolutionOfJson j
  let idle := Manufactured.idleTerms V.L V.u
  let orders := V.studies.map fun S =>
    s!"observed order ≈ {showFloat3 (approxOrder S.hc S.hf S.ec S.ef)} on the two finest of \
      {S.levels} meshes, formal {showShort S.pf} ± {showShort S.tol}; "
  let faces := if V.faces.isEmpty then "" else
    s!"{V.faces.length} boundary conditions proved on their faces; "
  let vars := ", ".intercalate V.names.toList
  let few := (V.studies.filter fun S => S.levels < 4).length
  pure ("verified",
    s!"  (L u = f at every point, coefficient by coefficient: variables \
      {vars}, {V.L.length} operator terms, solution of degree \
      {mmsDegree V.u}; {faces}{String.join orders}",
    (if idle.isEmpty then [] else
      [s!"a solution that exercises every term: operator terms {idle} (counted from 0) vanish \
        on this one, so mistakes in them stay hidden"]) ++
    (if V.studies.isEmpty then
      ["a mesh study of the code against this solution (field \"convergence\")"]
    else
      (if 0 < few then
        ["at least four meshes in each study, to show the asymptotic range"] else []) ++
      ["errors computed by the code run with this source term and these boundary data, \
          against this solution (the checker trusts the error values)",
        "systematic mesh refinement",
        "round-off and iterative errors at most 1% of the finest discretization error"]) ++
    ["every option of the code exercised by some manufactured solution (this one covers a \
        linear operator with polynomial coefficients)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "manufactured-solution", check := checkManufacturedSolution }]

end Englib.Cert.Kinds.CoreVerificationManufactured
