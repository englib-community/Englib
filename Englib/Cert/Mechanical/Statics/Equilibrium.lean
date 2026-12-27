/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Statics.Wrench.Defs

/-!
# Static-equilibrium certificates (JSON)

A `static-equilibrium` certificate claims that the applied loads and the
support reactions of a structure (for example, one load combination of a 3D
frame analysis) balance, within tolerances:

```json
{ "kind": "static-equilibrium",
  "applied":   [{"point": [x, y, z], "force": [Fx, Fy, Fz], "moment": [Mx, My, Mz]}, ...],
  "reactions": [{"point": [...], "force": [...], "moment": [...]}, ...],
  "forceTolerance": {...}, "momentTolerance": {...} }
```

all exact rationals (coherent units, e.g. N and N·mm). Distributed member
loads enter through their resultants at the centroid of the load (the
midpoint for a uniform load). The checker verifies `|Σ F_k| ≤ τ_F` and
`|Σ (p × F + M)_k| ≤ τ_M` about the origin for every axis `k`.

## Main definitions

* `Cert.WrenchLit`, `Cert.EquilibriumLit`, `Cert.VerifiedEquilibrium`.
* `Cert.verifyEquilibriumJson`.

## Main statements

* `Cert.VerifiedEquilibrium.abs_momentAbout_le` (in
  `Englib.Cert.Mechanical.Statics.Equilibrium.Meaning`): the moment about **any** point `A` is
  within `τ_M + (|A₀| + |A₁| + |A₂|) τ_F`.

## Tags

certificate, equilibrium, reactions, wrench, frame, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A wrench (raw): point, force, moment, three rationals each. -/
structure WrenchLit where
  /-- Point of application. -/
  point : Array RatLit
  /-- Force. -/
  force : Array RatLit
  /-- Moment; default zero. -/
  moment : Array RatLit := #[⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩]
  deriving ToJson, Repr, Inhabited

instance : FromJson WrenchLit where
  fromJson? j := do
    pure { point := ← j.getObjValAs? _ "point", force := ← j.getObjValAs? _ "force"
           moment := ← getOpt j "moment" #[⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩] }

/-- Raw (untrusted) static-equilibrium certificate. -/
structure EquilibriumLit where
  /-- Must be `"static-equilibrium"`. -/
  kind : String
  /-- Applied loads (and load resultants). -/
  applied : Array WrenchLit
  /-- Support reactions. -/
  reactions : Array WrenchLit
  /-- Tolerance on each component of the resultant force. -/
  forceTolerance : RatLit
  /-- Tolerance on each component of the moment about the origin. -/
  momentTolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified static-equilibrium certificate. -/
structure VerifiedEquilibrium where
  /-- Number of wrenches (applied and reactions). -/
  n : Nat
  /-- All wrenches. -/
  ws : Fin n → Wrench Rat
  /-- Number of applied wrenches (the first ones). -/
  numApplied : Nat
  /-- Force tolerance. -/
  τF : Rat
  /-- Moment tolerance. -/
  τM : Rat
  /-- **Proof** of equilibrium within the tolerances. -/
  balanced : Wrench.BalancedQ τF τM ws

section Parse

/-- Read one wrench (force and moment) of the certificate, refusing a bad entry by name. -/
def parseWrench (name : String) (w : WrenchLit) : Except String (Wrench Rat) := do
  checkVector s!"{name}.point" w.point 3
  checkVector s!"{name}.force" w.force 3
  checkVector s!"{name}.moment" w.moment 3
  pure ⟨fun k => vecEntry w.point k, fun k => vecEntry w.force k, fun k => vecEntry w.moment k⟩

/-- Validate a raw static-equilibrium certificate. -/
def verifyEquilibrium (c : EquilibriumLit) : Except String VerifiedEquilibrium := do
  unless c.kind = "static-equilibrium" do
    throw s!"kind: expected \"static-equilibrium\", got \"{c.kind}\""
  for (r, nm) in [(c.forceTolerance, "forceTolerance"), (c.momentTolerance, "momentTolerance")] do
    if r.den = 0 then throw s!"{nm}: zero denominator"
  let ap ← (c.applied.toList.zip (List.range c.applied.size)).mapM fun (w, i) =>
    parseWrench s!"applied[{i}]" w
  let re ← (c.reactions.toList.zip (List.range c.reactions.size)).mapM fun (w, i) =>
    parseWrench s!"reactions[{i}]" w
  let all := (ap ++ re).toArray
  let n := all.size
  needSome "applied, reactions" "load" n
  let ws : Fin n → Wrench Rat := fun i => all[i]
  let τF := c.forceTolerance.toRat
  let τM := c.momentTolerance.toRat
  let axis : Fin 3 → String := fun k => ["X", "Y", "Z"].getD k.val "?"
  if let some k := (List.finRange 3).find? fun k => ¬ (Wrench.resultantQ ws k).abs ≤ τF then
    throw s!"force balance fails along {axis k}: |ΣF| = {(Wrench.resultantQ ws k).abs} > {τF}"
  if let some k := (List.finRange 3).find? fun k =>
      ¬ (Wrench.momentAboutQ (fun _ => 0) ws k).abs ≤ τM then
    throw s!"moment balance about the origin fails about {axis k}: \
      |ΣM| = {(Wrench.momentAboutQ (fun _ => 0) ws k).abs} > {τM}"
  if h : Wrench.BalancedQ τF τM ws then pure ⟨n, ws, ap.length, τF, τM, h⟩
  else throw "certificate invalid"

/-- `verifyEquilibrium` of a certificate's JSON value. -/
def verifyEquilibriumOfJson (j : Json) : Except String VerifiedEquilibrium := do
  let c ← fromJson? (α := EquilibriumLit) j
  verifyEquilibrium c

/-- Parse a JSON string and `verifyEquilibrium` it. -/
def verifyEquilibriumJson (s : String) : Except String VerifiedEquilibrium := do
  let j ← Json.parse s
  verifyEquilibriumOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalStaticsEquilibrium

open Englib.Run Englib.Cert

/-- Checks `static-equilibrium` certificates. -/
def checkStaticEquilibrium : KindCheck := .custom fun kind contents report => do
  match verifyEquilibriumJson contents with
  | .ok V =>
    report true [("kind", kind), ("verdict", "balanced"), ("wrenches", V.n),
      ("forceTolerance", toString V.τF), ("momentTolerance", toString V.τM)]
      (s!"  (balanced: |ΣF| ≤ {V.τF} and |ΣM_O| ≤ {V.τM} per axis, hence about any point " ++
        s!"with the propagated tolerance; wrenches = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "static-equilibrium", check := checkStaticEquilibrium }]

end Englib.Cert.Kinds.MechanicalStaticsEquilibrium
