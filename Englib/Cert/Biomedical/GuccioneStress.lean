/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Guccione.Defs

/-!
# Guccione law stress certificates (JSON)

A `guccione-stress` certificate gives, at material points, the deformation gradient `F` (in
fibre coordinates, `e₁` along the fibres) and the passive second Piola–Kirchhoff stress `S`
computed by a cardiac mechanics code for the Guccione law (`Englib.Biomedical.Guccione`; the law
of the benchmark of Land et al., Proc. R. Soc. A 471 (2015) 20150641), optionally the strain
energy `W`. The checker computes `E = (Fᵀ F − I) / 2`, `Q` and `C e^Q B_ij E_ij` itself, with
proved bounds of the exponential, and checks every claimed component within `tolerance`. It is a
unit test of the material routine, the part of a mechanics code where a factor of 2 on the
shear terms is easy to get wrong.

```json
{ "kind": "guccione-stress",
  "material": {"C": {...}, "bf": {...}, "bt": {...}, "bfs": {...}},
  "tolerance": {...},
  "points": [ { "F": [[...], [...], [...]], "S": [[...], [...], [...]], "W": {...} } ] }
```

## Main definitions

* `Cert.GuccioneLit`, `Cert.VerifiedGuccione`, `Cert.verifyGuccioneJson`.

## Main statements

In `Englib.Cert.Biomedical.GuccioneStress.Meaning`: every claimed `S_ij` is within the
tolerance of `∂W/∂E_ij`, and every claimed `W` within the tolerance of `W`.

## Tags

certificate, JSON, cardiac mechanics, Guccione law, constitutive law, code verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Guccione

/-- A material point, read. -/
structure GuccionePoint where
  /-- Deformation gradient, fibre coordinates. -/
  F : M3
  /-- Claimed passive second Piola–Kirchhoff stress. -/
  S : M3
  /-- Claimed strain energy, if any. -/
  W : Option Rat

/-- A point passes: every `S_ij`, and `W` if given, within the tolerance. -/
def PointOk (P : Params) (tol : Rat) (p : GuccionePoint) : Prop :=
  StressOk P p.F p.S tol ∧
    ∀ w ∈ p.W.toList, w - tol ≤ energyLo P (strain p.F) ∧ energyHi P (strain p.F) ≤ w + tol

instance (P : Params) (tol : Rat) (p : GuccionePoint) : Decidable (PointOk P tol p) := by
  unfold PointOk; infer_instance

/-- The parameters in JSON. -/
structure GuccioneMaterialLit where
  /-- `C` (stress units). -/
  C : RatLit
  /-- `b_f`. -/
  bf : RatLit
  /-- `b_t`. -/
  bt : RatLit
  /-- `b_fs`. -/
  bfs : RatLit
  deriving FromJson, ToJson, Repr

/-- A point in JSON. -/
structure GuccionePointLit where
  /-- Deformation gradient, rows. -/
  F : Array (Array RatLit)
  /-- Claimed stress, rows. -/
  S : Array (Array RatLit)
  /-- Claimed strain energy. -/
  W : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `guccione-stress` certificate. -/
structure GuccioneLit where
  /-- Must be `"guccione-stress"`. -/
  kind : String
  /-- The parameters of the law. -/
  material : GuccioneMaterialLit
  /-- Largest accepted difference, in stress units. -/
  tolerance : RatLit
  /-- The material points. -/
  points : Array GuccionePointLit
  /-- The code (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `guccione-stress` certificate. -/
structure VerifiedGuccione where
  /-- Parameters. -/
  P : Params
  /-- Tolerance. -/
  tol : Rat
  /-- The points. -/
  points : List GuccionePoint
  /-- `C ≥ 0`. -/
  hC : 0 ≤ P.C
  /-- **Proof** that every point passes. -/
  ok : ∀ p ∈ points, PointOk P tol p

/-- Read a 3 × 3 matrix. -/
def readM3 (what : String) (rows : Array (Array RatLit)) : Except String M3 := do
  unless rows.size = 3 ∧ rows.all (·.size = 3) do throw s!"{what}: must be 3 × 3"
  for r in rows do checkVector what r 3
  let m := rows.map fun r => r.map RatLit.toRat
  pure fun i j => (m.getD i #[]).getD j 0

/-- Validate a raw `guccione-stress` certificate. -/
def verifyGuccione (cert : GuccioneLit) : Except String VerifiedGuccione := do
  unless cert.kind = "guccione-stress" do
    throw s!"kind: expected \"guccione-stress\", got \"{cert.kind}\""
  let m := cert.material
  checkVector "material" #[m.C, m.bf, m.bt, m.bfs] 4
  checkVector "tolerance" #[cert.tolerance] 1
  let P : Params := ⟨m.C.toRat, m.bf.toRat, m.bt.toRat, m.bfs.toRat⟩
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  unless decide (0 ≤ P.C) do throw "material.C: must be nonnegative"
  if cert.points.isEmpty then throw "points: none given"
  let mut pts : List GuccionePoint := []
  for p in cert.points, k in [0:cert.points.size] do
    let F ← readM3 s!"points[{k}].F" p.F
    let S ← readM3 s!"points[{k}].S" p.S
    if let some w := p.W then checkVector s!"points[{k}].W" #[w] 1
    let pt : GuccionePoint := ⟨F, S, p.W.map RatLit.toRat⟩
    unless decide (PointOk P tol pt) do
      let E := strain F
      for i in [0:3] do
        for j in [0:3] do
          if hi : i < 3 then
            if hj : j < 3 then
              let a : Fin 3 := ⟨i, hi⟩
              let b : Fin 3 := ⟨j, hj⟩
              unless decide (S a b - tol ≤ stressLo P E a b ∧ stressHi P E a b ≤ S a b + tol) do
                throw s!"points[{k}]: S[{i + 1}][{j + 1}] is between \
                  {showShort (stressLo P E a b)} \
                  and {showShort (stressHi P E a b)} by the law (Q = {showShort (qOf P E)}), \
                  {showShort (S a b)} claimed (tolerance {showShort tol})"
      throw s!"points[{k}]: W is between {showShort (energyLo P E)} and \
        {showShort (energyHi P E)} by the law, {showShort ((pt.W).getD 0)} claimed \
        (tolerance {showShort tol})"
    pts := pts ++ [pt]
  if hC : 0 ≤ P.C then
    if h : ∀ p ∈ pts, PointOk P tol p then pure ⟨P, tol, pts, hC, h⟩
    else throw "internal: points"
  else throw "internal: material"

/-- Parse a JSON string and `verifyGuccione` it. -/
def verifyGuccioneJson (s : String) : Except String VerifiedGuccione := do
  let j ← Json.parse s
  let cert ← fromJson? (α := GuccioneLit) j
  verifyGuccione cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalGuccioneStress

open Englib.Run Englib.Cert Englib.Guccione

/-- Checks `guccione-stress` certificates. -/
def checkGuccione : KindCheck := .simple fun contents => do
  let V ← verifyGuccioneJson contents
  let js := V.points.map fun p => det p.F
  let jlo := js.foldl min (js.headD 1)
  let jhi := js.foldl max (js.headD 1)
  pure ("stress-ok",
    s!"  ({V.points.length} points, C = {showShort V.P.C}, b_f = {showShort V.P.bf}, \
      b_t = {showShort V.P.bt}, b_fs = {showShort V.P.bfs}; J = det F from {showShort jlo} to \
      {showShort jhi}; ",
    ["F and S are those of the code at its material points (the checker trusts them)",
      "only the passive stress of the law: the pressure term of an incompressible material \
        is not checked",
      "F must be given in fibre coordinates (e1 along the fibres)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "guccione-stress", check := checkGuccione }]

end Englib.Cert.Kinds.BiomedicalGuccioneStress
