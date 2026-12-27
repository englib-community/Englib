/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.Buckling
public import Englib.Core.Structure.Shakedown.Defs

/-!
# Shakedown certificates (JSON)

A `shakedown` certificate claims that a ductile structure settles into an elastic answer under
loads that vary again and again in a range, `required` times the polytope of its `corners`; or that
it never does. It gives the parts of the structure (their coefficients in the equations of
equilibrium, their flexibility and their limits), the elastic answer at every corner, and

* a `residual`: self-balanced internal forces that, added to `factor` times each elastic answer,
  stay within the limits, with `required < factor` (Melan); and
* a `mechanism`: plastic multipliers at the corners, whose plastic strains add up to one that fits a
  displacement (Koiter), which gives an upper bound of the load factor.

With a residual the claim is that the structure shakes down, and a mechanism, if given, brackets the
factor. With a mechanism alone, whose bound is below `required`, the claim is that it never does.

## Main definitions

* `Cert.ShakedownLit`, `Cert.VerifiedShakedown`, `Cert.verifyShakedownJson`.

## Main statements

In `Englib.Cert.Core.Structure.Shakedown.Meaning`:

* `Cert.VerifiedShakedown.work_le`: the total plastic work of every history is bounded.
* `Cert.VerifiedShakedown.keeps_yielding`: beyond the mechanism's bound, plastic flow never ends.

## Tags

certificate, JSON, shakedown, Melan, Koiter, ratcheting
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Shakedown

/-- A coefficient of the equations of equilibrium (raw). -/
structure ShakedownTermLit where
  /-- The equation, from 0. -/
  equation : Nat
  /-- What a unit of the internal force adds to it. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- A linear limit of a part (raw): `normal · forces ≤ limit`. -/
structure ShakedownLimitLit where
  /-- Coefficients of the internal forces. -/
  normal : Array RatLit
  /-- The limit, above 0. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A part of the structure (raw). -/
structure ShakedownPartLit where
  /-- Its name. -/
  name : String
  /-- Per internal force, its coefficients in the equations. -/
  equilibrium : Array (Array ShakedownTermLit)
  /-- Flexibility matrix: elastic strains per internal force. -/
  flexibility : Array (Array RatLit)
  /-- The strength. -/
  limits : Array ShakedownLimitLit
  deriving FromJson, ToJson, Repr

/-- A corner of the range of loads (raw), with its elastic answer. -/
structure ShakedownCornerLit where
  /-- Its name. -/
  name : String
  /-- The load of each equation. -/
  load : Array RatLit
  /-- Imposed strains, per part and internal force (from temperature, for example). Left out: 0. -/
  imposed : Option (Array (Array RatLit))
  /-- The elastic internal forces, per part. -/
  forces : Array (Array RatLit)
  /-- The elastic displacement, one per equation. -/
  displacement : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A mechanism of a load cycle (raw). -/
structure ShakedownMechanismLit where
  /-- The displacement that the plastic strains of a cycle add up to. -/
  displacement : Array RatLit
  /-- Per corner and part, a multiplier for each limit of the part. -/
  multipliers : Array (Array (Array RatLit))
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ShakedownLit where
  /-- Must be `"shakedown"`. -/
  kind : String
  /-- Number of equations of equilibrium. -/
  equations : Nat
  /-- The parts. -/
  parts : Array ShakedownPartLit
  /-- The corners of the range of loads. -/
  corners : Array ShakedownCornerLit
  /-- The load factor of the claim. -/
  required : RatLit
  /-- The load factor of the residual forces. -/
  factor : Option RatLit
  /-- Self-balanced internal forces, per part. -/
  residual : Option (Array (Array RatLit))
  /-- The mechanism. -/
  mechanism : Option ShakedownMechanismLit
  deriving FromJson, ToJson, Repr

/-- A mechanism that passes the check, on the corners `cs`. -/
structure ShakedownMechanism {E : Nat} (el : Fin E → Part) (cs : List (Corner el)) where
  /-- The corners with their multipliers. -/
  steps : List (Corner el × Multipliers E)
  /-- The displacement. -/
  v : Array Rat
  /-- They are the corners of the certificate. -/
  same : steps.map (·.1) = cs
  /-- **Proof** of the check. -/
  ok : MechanismQ el steps v

/-- What a verified certificate shows. -/
inductive ShakedownResult {E : Nat} (el : Fin E → Part) (d : Nat) (cs : List (Corner el))
    (g : Rat) where
  /-- It shakes down: safe residual forces `ρ` at the factor `f > g`; a mechanism may bracket it. -/
  | settles (f : Rat) (ρ : Field el) (safe : SafeQ el d cs f ρ) (above : g < f)
      (upper : Option (ShakedownMechanism el cs))
  /-- It never does: a mechanism whose bound is below `g`. -/
  | fails (m : ShakedownMechanism el cs) (below : upperQ el m.steps < g)

/-- A verified shakedown certificate. -/
structure VerifiedShakedown where
  /-- Number of equations. -/
  d : Nat
  /-- Number of parts. -/
  E : Nat
  /-- The parts. -/
  el : Fin E → Part
  /-- A lower bound of the flexibility of each part. -/
  κ : Fin E → Rat
  /-- Factors of the flexibility minus `κ`. -/
  L : ∀ e, Fin (el e).size → Fin (el e).size → Rat
  /-- Its pivots. -/
  D : ∀ e, Fin (el e).size → Rat
  /-- **Proof** that the parts are usable. -/
  partsOK : ∀ e, (el e).OK d (κ e) (L e) (D e)
  /-- The corners, with their elastic answers. -/
  cs : List (Corner el)
  /-- There is at least one. -/
  ne : cs ≠ []
  /-- **Proof** of the elastic answers. -/
  cornersOK : ∀ c ∈ cs, c.OK d
  /-- The load factor of the claim. -/
  g : Rat
  /-- It is above 0. -/
  pos : 0 < g
  /-- What was shown. -/
  result : ShakedownResult el d cs g

section Parse

/-- A part that passes the check, with its evidence. -/
structure OkPart (d : Nat) where
  /-- Its name. -/
  name : String
  /-- The part. -/
  part : Part
  /-- A lower bound of its flexibility. -/
  κ : Rat
  /-- Factors of the flexibility minus `κ`. -/
  L : Fin part.size → Fin part.size → Rat
  /-- Its pivots. -/
  D : Fin part.size → Rat
  /-- **Proof** of the check. -/
  ok : part.OK d κ L D

/-- Read a part and check it. The bound `κ` is half the inverse of the trace of the stiffness (the
inverse of the flexibility), which is below its lowest eigenvalue. -/
def shakedownPart (d : Nat) (p : ShakedownPartLit) : Except String (OkPart d) := do
  let nm := s!"part \"{p.name}\""
  let n := p.equilibrium.size
  if n = 0 then throw s!"{nm}: equilibrium: no internal force"
  checkMatrix s!"{nm}: flexibility" p.flexibility n n
  for col in p.equilibrium do
    for t in col do
      if t.value.den = 0 then throw s!"{nm}: equilibrium: zero denominator"
      unless t.equation < d do
        throw s!"{nm}: equilibrium: equation {t.equation} does not exist (there are {d}, \
          numbered from 0)"
  if p.limits.isEmpty then throw s!"{nm}: limits: none is given"
  for r in p.limits do
    checkVector s!"{nm}: limits: normal" r.normal n
    if r.limit.den = 0 then throw s!"{nm}: limits: zero denominator"
    unless 0 < r.limit.toRat do
      throw s!"{nm}: limits: a limit must be above 0, got {showShort r.limit.toRat}"
  let cols := p.equilibrium.map fun col => col.toList.map fun t => (t.equation, t.value.toRat)
  let flex := p.flexibility.map (·.map RatLit.toRat)
  let limits := p.limits.toList.map fun r => (r.normal.map RatLit.toRat, r.limit.toRat)
  let part : Part := ⟨n, fun i => cols.getD i [], fun i j => (flex.getD i #[]).getD j 0,
    limits.map fun r => (fun i => r.1.getD i 0, r.2)⟩
  let some inv := invertQ? flex | throw s!"{nm}: flexibility: the matrix is singular"
  let trace := ((List.range n).map fun i => (inv.getD i #[]).getD i 0).sum
  let κ := 1 / (2 * trace)
  let (l, dd) := ldlCompute n fun i j =>
    (flex.getD i #[]).getD j 0 - if i = j then κ else 0
  let L : Fin part.size → Fin part.size → Rat := fun i j => (l.getD i #[]).getD j 0
  let D : Fin part.size → Rat := fun i => dd.getD i 0
  if h : part.OK d κ L D then return ⟨p.name, part, κ, L, D, h⟩
  throw s!"{nm}: flexibility: the matrix must be symmetric and positive definite"

variable {d E : Nat}

/-- Read a field: one list per part, one number per internal force. -/
def shakedownField (what : String) (names : Fin E → String) (el : Fin E → Part)
    (a : Array (Array RatLit)) : Except String (Field el) := do
  unless a.size = E do throw s!"{what}: {a.size} parts, expected {E}"
  for e in List.finRange E do
    checkVector s!"{what}, part \"{names e}\"" (a.getD e #[]) (el e).size
  let b := a.map (·.map RatLit.toRat)
  pure fun e i => (b.getD e #[]).getD i 0

/-- The first equation in which the internal forces do not balance `p`, with what they give. -/
def unbalanced (el : Fin E → Part) (s : Field el) (p : Array Rat) : Option (Nat × Rat × Rat) :=
  let t := gather p.size (terms el s)
  ((List.range p.size).find? fun q => t.getD q 0 ≠ p.getD q 0).map fun q =>
    (q, t.getD q 0, p.getD q 0)

/-- Read a corner and check its elastic answer. -/
def shakedownCorner (d : Nat) (names : Fin E → String) (el : Fin E → Part)
    (c : ShakedownCornerLit) : Except String {c : Corner el // c.OK d} := do
  let nm := s!"corner \"{c.name}\""
  checkVector s!"{nm}: load" c.load d
  checkVector s!"{nm}: displacement" c.displacement d
  let imposed : Field el ← match c.imposed with
    | none => pure (fun _ _ => 0)
    | some a => shakedownField s!"{nm}: imposed" names el a
  let s ← shakedownField s!"{nm}: forces" names el c.forces
  let k : Corner el := ⟨c.load.map RatLit.toRat, imposed, s, c.displacement.map RatLit.toRat⟩
  if h : k.OK d then return ⟨k, h⟩
  if let some (q, got, want) := unbalanced el s k.load then
    throw s!"{nm}: equation {q}: the elastic forces give {exactText got}, the load is \
      {exactText want}"
  for e in List.finRange E do
    for i in List.finRange (el e).size do
      let strain := psum (fun j => (el e).flex i j * s e j) + imposed e i
      unless strain = strainOf el k.u e i do
        throw s!"{nm}: part \"{names e}\", internal force {i.val}: the elastic strain is \
          {exactText strain}, the displacement gives {exactText (strainOf el k.u e i)}"
  throw s!"{nm}: the elastic answer is not right"

/-- Read a mechanism and check it. -/
def shakedownMechanism (d : Nat) (names : Fin E → String) (el : Fin E → Part)
    (cs : List (Corner el)) (m : ShakedownMechanismLit) :
    Except String (ShakedownMechanism el cs) := do
  checkVector "mechanism: displacement" m.displacement d
  let ls ← m.multipliers.toList.mapM fun a => do
    unless a.size = E do throw s!"mechanism: multipliers for {a.size} parts, expected {E}"
    for e in List.finRange E do
      checkVector s!"mechanism: multipliers of part \"{names e}\"" (a.getD e #[])
        (el e).limits.length
    let b := a.map fun r => (r.map RatLit.toRat).toList
    pure (fun e => b.getD e.val [] : Multipliers E)
  let v := m.displacement.map RatLit.toRat
  if hl : cs.length = ls.length then
    let steps := cs.zip ls
    if h : MechanismQ el steps v then
      return ⟨steps, v, List.map_fst_zip (Nat.le_of_eq hl), h⟩
    if ls.any fun l => (List.finRange E).any fun e => (l e).any (· < 0) then
      throw "mechanism: a multiplier is negative"
    unless 0 < elasticWork el steps do
      throw "mechanism: the elastic forces do no positive work on it"
    throw "mechanism: the plastic strains of a cycle do not fit the displacement"
  else throw s!"mechanism: multipliers for {ls.length} corners, expected {cs.length}"

/-- Validate a raw `shakedown` certificate. -/
def verifyShakedown (c : ShakedownLit) : Except String VerifiedShakedown := do
  unless c.kind = "shakedown" do
    throw s!"kind: expected \"shakedown\", got \"{c.kind}\""
  let d := c.equations
  if d = 0 then throw "equations: at least one is needed"
  -- a displacement of every equation is given at every corner, so this also bounds the memory
  if c.parts.isEmpty then throw "parts: none is given"
  if c.corners.isEmpty then throw "corners: none is given"
  let ps ← c.parts.mapM (shakedownPart d)
  let E := ps.size
  let el : Fin E → Part := fun e => ps[e].part
  let names : Fin E → String := fun e => ps[e].name
  let partsOK : ∀ e, (el e).OK d (ps[e].κ) (ps[e].L) (ps[e].D) := fun e => ps[e].ok
  let ks ← c.corners.toList.mapM (shakedownCorner d names el)
  let cs := ks.map (·.1)
  let cornersOK : ∀ k ∈ cs, Corner.OK d k := fun k hk => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
    exact x.2
  if c.required.den = 0 then throw "required: zero denominator"
  let g := c.required.toRat
  if ne : cs ≠ [] then
    if pos : 0 < g then
      let mech ← c.mechanism.mapM (shakedownMechanism d names el cs)
      let done := VerifiedShakedown.mk d E el (fun e => ps[e].κ) (fun e => ps[e].L)
        (fun e => ps[e].D) partsOK cs ne cornersOK g pos
      match c.residual, c.factor with
      | some r, some f =>
        if f.den = 0 then throw "factor: zero denominator"
        let f := f.toRat
        let ρ ← shakedownField "residual" names el r
        if safe : SafeQ el d cs f ρ then
          if above : g < f then return done (.settles f ρ safe above mech)
          throw s!"factor: {exactText f} is not above the required {exactText g}: the bound of the \
            plastic work needs some room"
        if let some (q, got, _) := unbalanced el ρ (Array.replicate d 0) then
          throw s!"residual: equation {q}: the forces give {exactText got}, not 0: they are not \
            self-balanced"
        for (k, cl) in cs.zip c.corners.toList do
          for e in List.finRange E do
            for r in (el e).limits do
              let x := psum fun i => r.1 i * (f * k.s e i + ρ e i)
              unless x ≤ r.2 do
                throw s!"corner \"{cl.name}\", part \"{names e}\": {showShort x} is beyond its \
                  limit {showShort r.2} at the factor {showShort f}"
        throw "residual: not safe"
      | none, none =>
        match mech with
        | none => throw "give residual and factor, or mechanism, or both"
        | some m =>
          if below : upperQ el m.steps < g then return done (.fails m below)
          throw s!"mechanism: its bound {exactText (upperQ el m.steps)} is not below the required \
            {exactText g}, so it does not rule out shakedown"
      | _, _ => throw "residual and factor go together"
    else throw s!"required: must be above 0, got {showShort g}"
  else throw "corners: none is given"

/-- `verifyShakedown` of a certificate's JSON value. -/
def verifyShakedownOfJson (j : Json) : Except String VerifiedShakedown := do
  let c ← fromJson? (α := ShakedownLit) j
  verifyShakedown c

/-- Parse a JSON string and `verifyShakedown` it. -/
def verifyShakedownJson (s : String) : Except String VerifiedShakedown := do
  let j ← Json.parse s
  verifyShakedownOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreShakedown

open Englib.Run Englib.Cert Englib.Shakedown

/-- Checks `shakedown` certificates. -/
def checkShakedown : KindCheck := .json fun j => do
  let V ← verifyShakedownOfJson j
  let size := s!"{V.E} parts, {V.cs.length} corners"
  let needs := ["strength and flexibility of the parts", "ductility of the parts",
    "separate buckling and fatigue checks"]
  match V.result with
  | .settles f ρ _ _ up =>
    let top := match up with
      | none => ""
      | some m => s!", and not beyond {showDecUp (upperQ V.el m.steps) 4}"
    pure ("shakes-down", s!"  (at {showDec V.g 4} times the range of loads, in any order and for \
      any time, the total plastic work is at most \
      {showShort (roundSig (workBoundQ V.el f V.g ρ) true)}; it shakes down up to \
      {showDec f 4}{top}; {size}; ", needs)
  | .fails m _ =>
    pure ("no-shakedown", s!"  (at {showDec V.g 4} times the range of loads; it can shake down \
      at most up to {showDecUp (upperQ V.el m.steps) 4}; {size}; ", needs)

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "shakedown", check := checkShakedown }]

end Englib.Cert.Kinds.CoreShakedown
