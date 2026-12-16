/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Concrete.Interaction

/-!
# Reinforced concrete interaction certificates (JSON)

An `rc-interaction` certificate gives a section (layers of concrete, bars of steel), the laws of
its materials, and planes of strain with the axial force and moment each one gives:

```json
{ "kind": "rc-interaction",
  "concrete": {"fc": {}, "strainPeak": {}, "strainUltimate": {}, "exponent": 2},
  "steel": {"fy": {}, "modulus": {}, "strainUltimate": {}},
  "layers": [{"top": {}, "bottom": {}, "width": {}}], "bars": [{"depth": {}, "area": {}}],
  "reference": {},
  "points": [{"strainTop": {}, "slope": {}, "N": {}, "M": {}}] }
```

The strain at depth `d` is `strainTop + slope · d` (shortening positive). `N` is the axial force
(compression positive), `M` the moment about the depth `reference`.

## Main definitions

* `Cert.RCInteractionLit`, `Cert.VerifiedRCInteraction`, `Cert.verifyRCInteractionJson`.

## Main statements

* `Cert.VerifiedRCInteraction.axial_eq`, `moment_eq`: each claimed `N` and `M` is the integral
  of the stresses over the section plus the forces of the bars, for its plane of strain.
* `Cert.VerifiedRCInteraction.strain_le`: in each plane, the concrete strain is within its
  limit everywhere, and each bar's strain is within its limit.

## Tags

certificate, reinforced concrete, interaction diagram, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Concrete.Interaction

/-- The concrete law (raw). -/
structure RCConcreteLit where
  /-- Largest stress. -/
  fc : RatLit
  /-- Strain at the largest stress. -/
  strainPeak : RatLit
  /-- Largest strain allowed. -/
  strainUltimate : RatLit
  /-- Exponent of the parabola. -/
  exponent : Nat
  deriving FromJson, ToJson, Repr

/-- The steel law (raw). -/
structure RCSteelLit where
  /-- Yield stress. -/
  fy : RatLit
  /-- Modulus. -/
  modulus : RatLit
  /-- Largest strain allowed, in tension and in compression. -/
  strainUltimate : RatLit
  deriving FromJson, ToJson, Repr

/-- A layer of concrete (raw). -/
structure RCLayerLit where
  /-- Depth of its top. -/
  top : RatLit
  /-- Depth of its bottom. -/
  bottom : RatLit
  /-- Width. -/
  width : RatLit
  deriving FromJson, ToJson, Repr

/-- A bar (raw). -/
structure RCBarLit where
  /-- Depth. -/
  depth : RatLit
  /-- Area. -/
  area : RatLit
  deriving FromJson, ToJson, Repr

/-- A plane of strain and what it gives (raw). -/
structure RCPointLit where
  /-- Strain at depth 0. -/
  strainTop : RatLit
  /-- Change of strain per unit depth. -/
  slope : RatLit
  /-- Claimed axial force. -/
  N : RatLit
  /-- Claimed moment about the reference depth. -/
  M : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) interaction certificate. -/
structure RCInteractionLit where
  /-- Must be `"rc-interaction"`. -/
  kind : String
  /-- Concrete. -/
  concrete : RCConcreteLit
  /-- Steel. -/
  steel : RCSteelLit
  /-- Layers of concrete. -/
  layers : Array RCLayerLit
  /-- Bars. -/
  bars : Array RCBarLit
  /-- Depth about which moments are taken. -/
  reference : RatLit
  /-- Planes of strain. -/
  points : Array RCPointLit
  deriving FromJson, ToJson, Repr

/-- One checked point: plane of strain, axial force and moment. -/
structure RCPoint where
  /-- Strain at depth 0. -/
  e0 : ℚ
  /-- Slope of the strain. -/
  k : ℚ
  /-- Axial force. -/
  N : ℚ
  /-- Moment. -/
  M : ℚ

/-- A verified interaction certificate. -/
structure VerifiedRCInteraction where
  /-- The section. -/
  sec : Section ℚ
  /-- Reference depth of the moments. -/
  ref : ℚ
  /-- Largest concrete strain. -/
  εcu : ℚ
  /-- Largest steel strain. -/
  εsu : ℚ
  /-- The points. -/
  points : List RCPoint
  /-- **Checked**: the law has a positive peak strain. -/
  peak_pos : 0 < sec.law.e
  /-- **Checked**: the exponent is at least 1. -/
  exponent_pos : 1 ≤ sec.law.n
  /-- **Checked**: each point is admissible and gives its `N` and `M`. -/
  valid : ∀ p ∈ points, sec.Admissible p.e0 p.k εcu εsu ∧ p.N = sec.axial p.e0 p.k ∧
    p.M = sec.moment ref p.e0 p.k

namespace VerifiedRCInteraction

variable (V : VerifiedRCInteraction)

/-- **Each claimed `N` is the integral of the concrete stresses plus the forces of the bars.** -/
theorem axial_eq {p : RCPoint} (hp : p ∈ V.points) :
    (p.N : ℝ) = (V.sec.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom, (V.sec.law.map (↑)).stress (p.e0 + p.k * d)).sum +
      (V.sec.bars.map fun b =>
        ((b.area * V.sec.steel.stress (p.e0 + p.k * b.depth) : ℚ) : ℝ)).sum := by
  rw [(V.valid p hp).2.1]
  exact V.sec.axial_eq V.peak_pos V.exponent_pos p.e0 p.k

/-- **Each claimed `M` is the moment of the concrete stresses about the reference depth plus
that of the bars.** -/
theorem moment_eq {p : RCPoint} (hp : p ∈ V.points) :
    (p.M : ℝ) = (V.sec.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom,
          (V.sec.law.map (↑)).stress (p.e0 + p.k * d) * (V.ref - d)).sum +
      (V.sec.bars.map fun b => ((b.area * V.sec.steel.stress (p.e0 + p.k * b.depth) *
        (V.ref - b.depth) : ℚ) : ℝ)).sum := by
  rw [(V.valid p hp).2.2]
  exact V.sec.moment_eq V.peak_pos V.exponent_pos V.ref p.e0 p.k

/-- **In each plane, the concrete strain is within its limit at every depth.** -/
theorem strain_le {p : RCPoint} (hp : p ∈ V.points) {l : Layer ℚ} (hl : l ∈ V.sec.layers)
    {d : ℚ} (h0 : l.top ≤ d) (h1 : d ≤ l.bottom) : p.e0 + p.k * d ≤ V.εcu :=
  V.sec.strain_le (V.valid p hp).1 hl h0 h1

end VerifiedRCInteraction

/-- Why a point fails (for messages). -/
def rcPointWhy (S : Section ℚ) (ref εcu εsu : ℚ) (j : Nat) (p : RCPoint) : String := Id.run do
  let w := s!"points[{j}]"
  for (l, i) in S.layers.zipIdx do
    for (where_, d) in [("top", l.top), ("bottom", l.bottom)] do
      let e := p.e0 + p.k * d
      if εcu < e then
        return s!"{w}: the concrete strain at the {where_} of layers[{i}] is {showShort e}, \
          above strainUltimate {showShort εcu}"
  for (b, i) in S.bars.zipIdx do
    let e := p.e0 + p.k * b.depth
    if εsu < |e| then
      return s!"{w}: the strain of bars[{i}] is {showShort e}, beyond ± {showShort εsu} \
        (steel strainUltimate)"
  let n := S.axial p.e0 p.k
  if p.N ≠ n then
    return s!"{w}: N: the certificate says {showShort p.N}, but this plane of strain gives \
      exactly {exactText n}"
  let m := S.moment ref p.e0 p.k
  return s!"{w}: M: the certificate says {showShort p.M}, but this plane of strain gives \
    exactly {exactText m}"

/-- Validate a raw interaction certificate. -/
def verifyRCInteraction (c : RCInteractionLit) : Except String VerifiedRCInteraction := do
  unless c.kind = "rc-interaction" do
    throw s!"kind: expected \"rc-interaction\", got \"{c.kind}\""
  let rats : List (String × RatLit) := [("concrete.fc", c.concrete.fc),
    ("concrete.strainPeak", c.concrete.strainPeak),
    ("concrete.strainUltimate", c.concrete.strainUltimate), ("steel.fy", c.steel.fy),
    ("steel.modulus", c.steel.modulus), ("steel.strainUltimate", c.steel.strainUltimate),
    ("reference", c.reference)]
  for (name, r) in rats do
    if r.den = 0 then throw s!"{name}: zero denominator"
  for (name, r) in rats.take 6 do
    unless 0 < r.toRat do throw s!"{name}: must be positive"
  if c.concrete.exponent = 0 then throw "concrete.exponent: must be at least 1"
  if c.layers.isEmpty then throw "layers: none given"
  for (l, i) in c.layers.toList.zipIdx do
    checkVector s!"layers[{i}]" #[l.top, l.bottom, l.width] 3
    unless l.top.toRat < l.bottom.toRat do throw s!"layers[{i}]: top must be above bottom"
    unless 0 < l.width.toRat do throw s!"layers[{i}]: width must be positive"
  for (b, i) in c.bars.toList.zipIdx do
    checkVector s!"bars[{i}]" #[b.depth, b.area] 2
    unless 0 < b.area.toRat do throw s!"bars[{i}]: area must be positive"
  if c.points.isEmpty then throw "points: none given"
  for (p, i) in c.points.toList.zipIdx do
    checkVector s!"points[{i}]" #[p.strainTop, p.slope, p.N, p.M] 4
  let S : Section ℚ :=
    { law := ⟨c.concrete.fc.toRat, c.concrete.strainPeak.toRat, c.concrete.exponent⟩
      steel := ⟨c.steel.fy.toRat, c.steel.modulus.toRat⟩
      layers := c.layers.toList.map fun l => ⟨l.top.toRat, l.bottom.toRat, l.width.toRat⟩
      bars := c.bars.toList.map fun b => ⟨b.depth.toRat, b.area.toRat⟩ }
  let ref := c.reference.toRat
  let εcu := c.concrete.strainUltimate.toRat
  let εsu := c.steel.strainUltimate.toRat
  let pts : List RCPoint := c.points.toList.map fun p =>
    ⟨p.strainTop.toRat, p.slope.toRat, p.N.toRat, p.M.toRat⟩
  if he : 0 < S.law.e then
    if hn : 1 ≤ S.law.n then
      if hv : ∀ p ∈ pts, S.Admissible p.e0 p.k εcu εsu ∧ p.N = S.axial p.e0 p.k ∧
          p.M = S.moment ref p.e0 p.k then
        pure ⟨S, ref, εcu, εsu, pts, he, hn, hv⟩
      else
        let bad := pts.zipIdx.find? fun (p, _) => ¬ decide (S.Admissible p.e0 p.k εcu εsu ∧
          p.N = S.axial p.e0 p.k ∧ p.M = S.moment ref p.e0 p.k)
        throw <| match bad with
          | some (p, j) => rcPointWhy S ref εcu εsu j p
          | none => "points: a point does not match"
    else throw "concrete.exponent: must be at least 1"
  else throw "concrete.strainPeak: must be positive"

/-- Parse a JSON string and `verifyRCInteraction` it. -/
def verifyRCInteractionJson (s : String) : Except String VerifiedRCInteraction := do
  let j ← Json.parse s
  let c ← fromJson? (α := RCInteractionLit) j
  verifyRCInteraction c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilConcreteInteraction

open Englib.Run Englib.Cert

/-- Checks `rc-interaction` certificates. -/
def checkRcInteraction : KindCheck := .simple fun contents => do
  let V ← verifyRCInteractionJson contents
  pure ("points-exact",
    s!"  ({V.points.length} planes of strain, each within the strain limits, give exactly \
      the claimed axial forces and moments (integrals of the stresses over the section); ",
    ["the laws of the concrete and the steel and their numbers (from a code or tests)",
      "plane sections, no slip of the bars, no tension in the concrete; the concrete where \
        the bars are is not subtracted",
      "the rules of a code on the planes of strain (for example in uniform compression) \
        are checked elsewhere"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rc-interaction", check := checkRcInteraction }]

end Englib.Cert.Kinds.CivilConcreteInteraction
