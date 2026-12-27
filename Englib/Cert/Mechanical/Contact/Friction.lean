/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Contact.Friction.Defs

/-!
# Contact with dry friction: certificates (JSON)

A `friction-contact` certificate describes rigid bodies that touch each other, or the ground, on
flat patches with Coulomb friction, in the plane (`dim` 2) or in space (`dim` 3), and makes one of
three claims:

* `"balance"`: for every load case there are contact forces inside the friction cones that keep
  every body in balance. The evidence is these forces, at the corners of the patches.
* `"no-balance"`: for every load case there are none. The evidence is a virtual motion.
* `"force-closure"`: every force and couple on one body can be balanced. The evidence is the
  forces for the unit loads.

```json
{ "kind": "friction-contact", "dim": 2, "claim": "balance", "bodies": ["block"],
  "contacts": [{"name": "floor", "body": 0, "normal": [0, 1], "friction": "1/2",
                "points": [[-1, 0], [1, 0]]}],
  "cases": [{"name": "push", "loads": [{"body": 0, "point": [0, 1], "force": [1, -4]}],
             "forces": [[["-1/2", 1], ["-1/2", 3]]]}] }
```

## Main definitions

* `Cert.FrictionContactLit`, `Cert.VerifiedFrictionContact`, `Cert.verifyFrictionContactJson`.

## Main statements

In `Englib.Cert.Mechanical.Contact.Friction.Meaning`:

* `Cert.VerifiedFrictionContact.canHold`: contact forces exist for every sum of the load cases with
  factors that are not negative, and for every greater friction coefficient.
* `Cert.VerifiedFrictionContact.cannotHold`: no contact forces exist, for any smaller coefficient.
* `Cert.VerifiedFrictionContact.forceClosure`: force closure.

## Tags

certificate, JSON, contact, Coulomb friction, force closure
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open DryContact

/-- A contact patch (raw). -/
structure ContactPatchLit where
  /-- Its name, for messages. -/
  name : String
  /-- The body that the normal points into (its number in `bodies`). -/
  body : Nat
  /-- The body on the other side; left out: the ground. -/
  other : Option Nat
  /-- A normal vector of any length above 0, pointing into `body`. -/
  normal : Array RatLit
  /-- Coefficient of friction. -/
  friction : RatLit
  /-- The corners of the contact area (one: a point contact). -/
  points : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A load on a body (raw). -/
structure ContactLoadLit where
  /-- The body. -/
  body : Nat
  /-- The point where the force acts. -/
  point : Array RatLit
  /-- The force. -/
  force : Array RatLit
  /-- A couple: 3 components in space, 1 in the plane (anticlockwise). Left out: none. -/
  moment : Option (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A load case (raw), with its evidence. -/
structure ContactCaseLit where
  /-- Its name. -/
  name : String
  /-- The loads. -/
  loads : Array ContactLoadLit
  /-- For `"balance"`: per contact and per corner, the force on the contact's `body`. -/
  forces : Option (Array (Array (Array RatLit)))
  /-- For `"no-balance"`: per body, the velocity of its point at the origin and its rotation rate
  (`[u, w, θ]` in the plane, 6 numbers in space). -/
  motion : Option (Array (Array RatLit))
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure FrictionContactLit where
  /-- Must be `"friction-contact"`. -/
  kind : String
  /-- 2 (plane) or 3 (space). -/
  dim : Nat
  /-- `"balance"`, `"no-balance"` or `"force-closure"`. -/
  claim : String
  /-- Names of the bodies. -/
  bodies : Array String
  /-- The contacts. -/
  contacts : Array ContactPatchLit
  /-- The load cases (for `"balance"` and `"no-balance"`). -/
  cases : Option (Array ContactCaseLit)
  /-- For `"force-closure"`: the body. -/
  body : Option Nat
  /-- For `"force-closure"`: the contact forces of each unit load. -/
  unitForces : Option (Array (Array (Array (Array RatLit))))
  deriving FromJson, ToJson, Repr

/-- What a verified certificate shows about the patches `P`, with its evidence. -/
inductive FrictionContactResult {n k : Nat} (P : Fin k → Patch n) (planar : Bool) where
  /-- Contact forces balance each load case. -/
  | balance (cases : List {l : List (Load n) // ∃ S : List (Push k), BalanceQ P l S})
      (ne : cases ≠ [])
  /-- No contact forces balance any of the load cases. -/
  | escape (cases : List {l : List (Load n) // ∃ m : Fin n → Pair, EscapeQ P l m})
      (ne : cases ≠ [])
  /-- Contact forces balance every unit load on body `b`. -/
  | closure (b : Fin n)
      (ok : ∀ l ∈ unitLoads planar b, ∃ S : List (Push k), BalanceQ P [l] S)

/-- A verified friction contact certificate. -/
structure VerifiedFrictionContact where
  /-- Number of bodies. -/
  n : Nat
  /-- Number of contacts. -/
  k : Nat
  /-- The problem is in the plane. -/
  planar : Bool
  /-- The contacts. -/
  P : Fin k → Patch n
  /-- **Proof** that the contacts are usable. -/
  valid : ∀ j, (P j).Valid
  /-- What was shown. -/
  result : FrictionContactResult P planar
  /-- For the message only: the largest share of the friction used by the forces given. -/
  used : String

section Parse

/-- A point or a vector: 3 components in space; 2 in the plane, with 0 along z. -/
def contactVec (name : String) (dim : Nat) (a : Array RatLit) : Except String Vec := do
  checkVector name a dim
  pure ⟨vecEntry a 0, vecEntry a 1, if dim = 3 then vecEntry a 2 else 0⟩

/-- A couple or a rotation rate: 3 components in space, 1 (about z) in the plane, from entry
`i` of `a`. -/
def contactTurn (dim : Nat) (a : Array RatLit) (i : Nat) : Vec :=
  if dim = 3 then ⟨vecEntry a i, vecEntry a (i + 1), vecEntry a (i + 2)⟩
  else ⟨0, 0, vecEntry a i⟩

/-- Refuse a list of names in which one is given twice. -/
def distinctNames (what : String) (a : Array String) : Except String Unit := do
  let l := a.toList.mergeSort (· ≤ ·)
  if let some p := (l.zip l.tail).find? fun p => p.1 == p.2 then
    throw s!"{what}: the name \"{p.1}\" is given twice"

/-- A vector in a message. -/
def vecText (dim : Nat) (v : Vec) : String :=
  let l := if dim = 3 then [v.x, v.y, v.z] else [v.x, v.y]
  "(" ++ ", ".intercalate (l.map showShort) ++ ")"

/-- An upper bound of `√q`, in thousandths, for messages. -/
def rootThousandths (q : Rat) : Rat :=
  ((Nat.sqrt ((q * 1000000).ceil.toNat) + 1 : Nat) : Rat) / 1000

/-- The square of (tangent part / normal part) of the force `F`, when it presses. -/
def slopeSq (N F : Vec) : Rat :=
  let a := F.dot N
  if a = 0 then 0 else N.dot N * F.dot F / (a * a) - 1

variable {n k : Nat}

/-- Why the contact force `s` is refused, if it is. -/
def pushFault (dim : Nat) (P : Fin k → Patch n) (name : Fin k → String) (s : Push k) :
    Option String :=
  let p := P s.patch
  if ConeQ p.normal p.mu s.force then none else
  let head := s!"contact \"{name s.patch}\", point {vecText dim s.point}: the force \
    {vecText dim s.force} "
  if s.force.dot p.normal < 0 then some (head ++ "pulls; a contact can only push")
  else if s.force.dot p.normal = 0 then
    some (head ++ "acts along the surface with nothing pressing")
  else some (head ++ s!"needs a friction coefficient of about \
    {showShort (rootThousandths (slopeSq p.normal s.force))}, more than {showShort p.mu}")

/-- Read the contact forces of one load case and check that they balance its loads. -/
def checkForces (dim : Nat) (names : Array String) (P : Fin k → Patch n) (name : Fin k → String)
    (what : String) (loads : List (Load n)) (f : Array (Array (Array RatLit))) :
    Except String {S : List (Push k) // BalanceQ P loads S} := do
  unless f.size = k do throw s!"{what}: forces for {f.size} contacts, expected {k}"
  let mut S : List (Push k) := []
  for j in List.finRange k do
    let row := f.getD j #[]
    let cs := (P j).corners
    unless row.size = cs.length do
      throw s!"{what}, contact \"{name j}\": {row.size} forces for {cs.length} points"
    for (x, a) in cs.zip row.toList do
      S := ⟨j, x, ← contactVec s!"{what}, contact \"{name j}\"" dim a⟩ :: S
  if h : BalanceQ P loads S then return ⟨S, h⟩
  if let some e := S.reverse.findSome? (pushFault dim P name) then throw s!"{what}: {e}"
  let t := totals P loads S
  let left := (List.range n).find? fun i => t.getD i Pair.zero ≠ Pair.zero
  match left with
  | some i =>
    let w := t.getD i Pair.zero
    let couple := if dim = 3 then vecText 3 w.moment else showShort w.moment.z
    throw s!"{what}: body \"{names.getD i ""}\" is not in balance: a force {vecText dim w.force} \
      and a moment {couple} about the origin are left"
  | none => throw s!"{what}: a force does not act at a corner of its contact"

/-- Read the virtual motion of one load case and check that it escapes. -/
def checkMotion (dim : Nat) (P : Fin k → Patch n) (name : Fin k → String)
    (what : String) (loads : List (Load n)) (a : Array (Array RatLit)) :
    Except String {m : Fin n → Pair // EscapeQ P loads m} := do
  let dofs := if dim = 3 then 6 else 3
  checkMatrix s!"{what}: motion" a n dofs
  let rows : Array Pair := a.map fun r =>
    ⟨⟨vecEntry r 0, vecEntry r 1, if dim = 3 then vecEntry r 2 else 0⟩, contactTurn dim r dim⟩
  let m : Fin n → Pair := fun i => rows.getD i Pair.zero
  if h : EscapeQ P loads m then return ⟨m, h⟩
  for j in List.finRange k do
    let p := P j
    for x in p.corners do
      let v := relVelocity m p x
      unless decide (OpensQ p.normal p.mu v) do
        throw s!"{what}: at contact \"{name j}\", point {vecText dim x}, the relative velocity \
          {vecText dim v} does not open the contact at least {showShort p.mu} times as fast as it \
          slides, so contact forces could do work against the motion"
  throw s!"{what}: the loads do no positive work on the motion \
    ({showShort (loadPower m loads)}), so it shows nothing"

/-- Read the loads of a case. -/
def contactLoads (dim n : Nat) (what : String) (a : Array ContactLoadLit) :
    Except String (List (Load n)) :=
  (a.toList.zip (List.range a.size)).mapM fun (l, i) => do
    let nm := s!"{what}, load {i + 1}"
    let couple ← match l.moment with
      | none => pure Vec.zero
      | some m => checkVector s!"{nm}: moment" m (if dim = 3 then 3 else 1)
                  pure (contactTurn dim m 0)
    if h : l.body < n then
      pure ⟨⟨l.body, h⟩, ← contactVec s!"{nm}: point" dim l.point,
        ← contactVec s!"{nm}: force" dim l.force, couple⟩
    else throw s!"{nm}: body {l.body} does not exist (there are {n}, numbered from 0)"

/-- Read a contact and check that it is usable. -/
def contactPatch (dim n : Nat) (c : ContactPatchLit) :
    Except String {p : Patch n // p.Valid} := do
  let nm := s!"contact \"{c.name}\""
  let normal ← contactVec s!"{nm}: normal" dim c.normal
  if c.friction.den = 0 then throw s!"{nm}: friction: zero denominator"
  let corners ← c.points.toList.mapM (contactVec s!"{nm}: point" dim)
  let other ← match c.other with
    | none => pure none
    | some o => if h : o < n then pure (some (⟨o, h⟩ : Fin n))
                else throw s!"{nm}: other: body {o} does not exist"
  if h : c.body < n then
    let p : Patch n := ⟨⟨c.body, h⟩, other, normal, c.friction.toRat, corners⟩
    if hp : p.Valid then return ⟨p, hp⟩
    if corners.isEmpty then throw s!"{nm}: no point is given"
    if p.mu < 0 then throw s!"{nm}: friction must not be negative"
    if other = some p.body then throw s!"{nm}: a body cannot touch itself"
    throw s!"{nm}: the normal must not be 0"
  else throw s!"{nm}: body {c.body} does not exist (there are {n}, numbered from 0)"

/-- The largest share of the available friction that the forces use, rounded up, for messages. -/
def frictionUsed (P : Fin k → Patch n) (name : Fin k → String) (S : List (Push k)) :
    Option (Rat × String) :=
  S.foldl (init := none) fun best s =>
    let p := P s.patch
    if p.mu = 0 then best else
    let q := slopeSq p.normal s.force / (p.mu * p.mu)
    match best with
    | none => some (q, name s.patch)
    | some (b, _) => if b < q then some (q, name s.patch) else best

/-- Validate a raw `friction-contact` certificate. -/
def verifyFrictionContact (c : FrictionContactLit) : Except String VerifiedFrictionContact := do
  unless c.kind = "friction-contact" do
    throw s!"kind: expected \"friction-contact\", got \"{c.kind}\""
  unless c.dim = 2 ∨ c.dim = 3 do throw s!"dim: expected 2 or 3, got {c.dim}"
  let n := c.bodies.size
  if n = 0 then throw "bodies: none is given"
  if c.contacts.isEmpty then throw "contacts: none is given"
  distinctNames "bodies" c.bodies
  distinctNames "contacts" (c.contacts.map (·.name))
  let ps ← c.contacts.mapM (contactPatch c.dim n)
  let k := ps.size
  let P : Fin k → Patch n := fun j => ps[j].1
  let valid : ∀ j, (P j).Valid := fun j => ps[j].2
  let name : Fin k → String := fun j => (c.contacts[j.val]?.map (·.name)).getD ""
  let planar := c.dim = 2
  let usedText : Option (Rat × String) → String
    | none => ""
    | some (q, nm) => s!"; the forces given use up to \
        {showShort (min 100 (rootThousandths q * 100))}% of the friction, at contact \"{nm}\""
  let cases : Except String (List ContactCaseLit) := do
    let l := (c.cases.getD #[]).toList
    if l.isEmpty then throw "cases: no load case is given"
    distinctNames "cases" (l.toArray.map (·.name))
    if c.body.isSome || c.unitForces.isSome then
      throw "body, unitForces: only for the claim \"force-closure\""
    pure l
  match c.claim with
  | "balance" =>
    let out ← (← cases).mapM fun d => do
      let what := s!"case \"{d.name}\""
      if d.motion.isSome then throw s!"{what}: motion: only for the claim \"no-balance\""
      let some f := d.forces | throw s!"{what}: forces: missing"
      let loads ← contactLoads c.dim n what d.loads
      let r ← checkForces c.dim c.bodies P name what loads f
      pure ((⟨loads, r.1, r.2⟩ : {l : List (Load n) // ∃ S : List (Push k), BalanceQ P l S}),
        frictionUsed P name r.1)
    if h : out.map (·.1) ≠ [] then
      let used := (out.filterMap (·.2)).foldl (init := none) fun (b : Option (Rat × String)) x =>
        match b with | none => some x | some y => if y.1 < x.1 then some x else b
      pure ⟨n, k, planar, P, valid, .balance (out.map (·.1)) h, usedText used⟩
    else throw "cases: no load case is given"
  | "no-balance" =>
    let out ← (← cases).mapM fun d => do
      let what := s!"case \"{d.name}\""
      if d.forces.isSome then throw s!"{what}: forces: only for the claim \"balance\""
      let some a := d.motion | throw s!"{what}: motion: missing"
      let loads ← contactLoads c.dim n what d.loads
      let r ← checkMotion c.dim P name what loads a
      pure (⟨loads, r.1, r.2⟩ : {l : List (Load n) // ∃ m : Fin n → Pair, EscapeQ P l m})
    if h : out ≠ [] then pure ⟨n, k, planar, P, valid, .escape out h, ""⟩
    else throw "cases: no load case is given"
  | "force-closure" =>
    if c.cases.isSome then throw "cases: not for the claim \"force-closure\""
    let some b := c.body | throw "body: missing (the body that is held)"
    let some fs := c.unitForces | throw "unitForces: missing"
    if hb : b < n then
      let b : Fin n := ⟨b, hb⟩
      let units := unitLoads planar b
      unless fs.size = units.length do
        throw s!"unitForces: {fs.size} sets of forces, expected {units.length} (one per unit load)"
      let rec go : (us : List (Load n)) → (i : Nat) →
          Except String (PLift (∀ l ∈ us, ∃ S : List (Push k), BalanceQ P [l] S))
        | [], _ => pure ⟨by simp⟩
        | u :: us, i => do
          let r ← checkForces c.dim c.bodies P name s!"unit load {i + 1}" [u] (fs.getD i #[])
          let ⟨h⟩ ← go us (i + 1)
          pure ⟨fun l hl => by
            rcases List.mem_cons.1 hl with rfl | hl
            · exact ⟨r.1, r.2⟩
            · exact h l hl⟩
      let ⟨h⟩ ← go units 0
      pure ⟨n, k, planar, P, valid, .closure b h, ""⟩
    else throw s!"body: {b} does not exist (there are {n}, numbered from 0)"
  | other => throw s!"claim: expected \"balance\", \"no-balance\" or \"force-closure\", got \
      \"{other}\""

/-- `verifyFrictionContact` of a certificate's JSON value. -/
def verifyFrictionContactOfJson (j : Json) : Except String VerifiedFrictionContact := do
  let c ← fromJson? (α := FrictionContactLit) j
  verifyFrictionContact c

/-- Parse a JSON string and `verifyFrictionContact` it. -/
def verifyFrictionContactJson (s : String) : Except String VerifiedFrictionContact := do
  let j ← Json.parse s
  verifyFrictionContactOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalContactFriction

open Englib.Run Englib.Cert

/-- Checks `friction-contact` certificates. -/
def checkFrictionContact : KindCheck := .json fun j => do
  let V ← verifyFrictionContactOfJson j
  let size := s!"{V.n} {if V.n = 1 then "body" else "bodies"}, {V.k} \
    {if V.k = 1 then "contact" else "contacts"}"
  match V.result with
  | .balance cases _ =>
    pure ("can-balance", s!"  (contact forces exist for {cases.length} load \
      {if cases.length = 1 then "case" else "cases"}, every combination of them and every greater \
      friction coefficient; {size}{V.used}; ",
      ["friction coefficients at least those given",
        "that the bodies stay at rest: statics shows that they can, not that they do",
        "strength of the bodies"])
  | .escape cases _ =>
    pure ("cannot-balance", s!"  (no contact forces balance the loads, in {cases.length} load \
      {if cases.length = 1 then "case" else "cases"}, for these friction coefficients or smaller \
      ones: the bodies cannot stay at rest; {size}; ",
      ["friction coefficients at most those given"])
  | .closure b _ =>
    pure ("force-closure", s!"  (contact forces exist for every force and couple on body {b}, and \
      for every greater friction coefficient; {size}; ",
      ["friction coefficients at least those given",
        "that the contacts can press hard enough, and do", "strength of the bodies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "friction-contact", check := checkFrictionContact }]

end Englib.Cert.Kinds.MechanicalContactFriction
