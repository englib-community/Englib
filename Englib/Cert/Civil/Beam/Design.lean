/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Beam.Design

/-!
# Beam certificates (JSON)

A `beam` certificate claims that the bending stress and the deflection of a straight beam
stay within the given limits. In consistent units (for example N and mm):

```json
{ "kind": "beam", "support": "simple", "span": {}, "uniform": {}, "point": {},
  "modulus": {}, "inertia": {}, "fibre": {}, "stress": {}, "deflection": {} }
```

## Main definitions

* `Cert.BeamLit`, `Cert.VerifiedBeam`, `Cert.verifyBeamJson`.

## Main statements

* `Cert.VerifiedBeam.simple`, `Cert.VerifiedBeam.cantilever`: the limits hold along the beam.

## Implementation notes

The file states no result of the solver: the checker computes the bounds itself.

## Tags

certificate, beam, bending, JSON
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) beam certificate. -/
structure BeamLit where
  /-- Must be `"beam"`. -/
  kind : String
  /-- `"simple"` or `"cantilever"`. -/
  support : String
  /-- Span. -/
  span : RatLit
  /-- Uniform load per unit length. -/
  uniform : RatLit
  /-- Point load, at mid span or at the free end. -/
  point : RatLit
  /-- Young's modulus. -/
  modulus : RatLit
  /-- Second moment of area. -/
  inertia : RatLit
  /-- Distance from the axis to the farthest fibre. -/
  fibre : RatLit
  /-- Largest allowed stress. -/
  stress : RatLit
  /-- Largest allowed deflection. -/
  deflection : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified beam certificate. -/
structure VerifiedBeam where
  /-- The beam. -/
  design : Beam.Design
  /-- **Proof** of the check. -/
  ok : design.Check

/-- Beam on two supports: the limits hold on the half span. -/
theorem VerifiedBeam.simple (V : VerifiedBeam) (hs : V.design.support = .simple)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.SimpleHalf (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span / 2)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.simple_ok V.ok hs hb h0 hx hy

/-- Cantilever: the limits hold on the whole span. -/
theorem VerifiedBeam.cantilever (V : VerifiedBeam) (hs : V.design.support = .cantilever)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.Cantilever (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.cantilever_ok V.ok hs hb h0 hx hy

/-- The stress and the deflection of the beam as functions of span, loads and moment of
inertia, and those inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def beamModels (d : Beam.Design) : (Array ℚ → ℚ) × (Array ℚ → ℚ) × Array (String × ℚ) :=
  let e (xs : Array ℚ) : Beam.Design := ⟨d.support, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0,
    d.modulus, xs.getD 3 0, d.fibre, d.stress, d.deflection⟩
  (fun xs => (e xs).maxMoment * d.fibre / (xs.getD 3 0),
    fun xs => (e xs).maxDeflection / (d.modulus * xs.getD 3 0),
    #[("span", d.span), ("spread load", d.uniform), ("point load", d.point),
      ("moment of inertia", d.inertia)])

/-- Margins and sensitivity of a beam that passes, for the stress and for the deflection. -/
def beamAdvice (d : Beam.Design) : String :=
  let (fs, fd, xs) := beamModels d
  s!"{adviseOk fs xs d.stress true "stress"}. {adviseOk fd xs d.deflection true "deflection"}"

/-- Validate a raw beam certificate. -/
def verifyBeam (c : BeamLit) : Except String VerifiedBeam := do
  unless c.kind = "beam" do throw s!"kind: expected \"beam\", got \"{c.kind}\""
  checkVector "data" #[c.span, c.uniform, c.point, c.modulus, c.inertia, c.fibre, c.stress,
    c.deflection] 8
  let support ← match c.support with
    | "simple" => pure Beam.Support.simple
    | "cantilever" => pure Beam.Support.cantilever
    | s => throw s!"support: expected \"simple\" or \"cantilever\", got \"{s}\""
  let d : Beam.Design :=
    ⟨support, c.span.toRat, c.uniform.toRat, c.point.toRat, c.modulus.toRat, c.inertia.toRat,
      c.fibre.toRat, c.stress.toRat, c.deflection.toRat⟩
  if hs : d.Sound then
    if h1 : d.maxMoment * d.fibre ≤ d.stress * d.inertia then
      if h2 : d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia) then
        pure ⟨d, hs, h1, h2⟩
      else
        let v := d.maxDeflection / (d.modulus * d.inertia)
        throw s!"the beam may bend {showShort v}, more than the limit {showShort d.deflection}\
          {beyondText v d.deflection}.{(fun (_, f, xs) => adviseFail f xs d.deflection true)
            (beamModels d)}"
    else
      let v := d.maxMoment * d.fibre / d.inertia
      throw s!"the stress may reach {showShort v}, more than the limit {showShort d.stress}\
        {beyondText v d.stress}.{(fun (f, _, xs) => adviseFail f xs d.stress true)
          (beamModels d)}"
  else throw ("data: span, modulus, inertia and fibre must be positive, " ++
    "loads must not be negative")

/-- Parse a JSON string and `verifyBeam` it. -/
def verifyBeamJson (s : String) : Except String VerifiedBeam := do
  let j ← Json.parse s
  let c ← fromJson? (α := BeamLit) j
  verifyBeam c

end Englib.Cert
