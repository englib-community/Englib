/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Plastic.Defs

/-!
# Plastic collapse of plane frames: certificates (JSON)

A `frame-collapse` certificate claims that a rigid, perfectly plastic plane frame carries a load
pattern times a required factor, and brackets its collapse load factor. It is a `frame`
certificate whose `loads` are the pattern `p`, whose members balance `factor × p` plus the
reactions, with three more fields:

```json
{ "kind": "frame-collapse", "coords": [], "loads": [], "reactions": [], "supports": [],
  "members": [], "factor": {}, "required": {}, "motion": [[{}, {}, {}]] }
```

`motion` is a collapse mechanism: the velocities `(u, w, θ)` of every node, zero where a support
restrains it, on which the pattern does positive work.

## Main definitions

* `Cert.FrameCollapseLit`, `Cert.VerifiedFrameCollapse`, `Cert.verifyFrameCollapseJson`.
* `Cert.VerifiedFrameCollapse.upper`: the factor of the mechanism, an upper bound of the collapse
  factor.

## Main statements

In `Englib.Cert.Civil.Frame.Collapse.Meaning`:

* `Cert.VerifiedFrameCollapse.carries`: **no mechanism collapses under `required × p`**.
* `Cert.VerifiedFrameCollapse.le_upper`: **no state within the strengths carries more than
  `upper × p`**.

## Implementation notes

The member checks are those of `frame` (`verifyFrameAt`), with loads `factor × p`. The
dissipation of a member's stretching needs its length, a square root: the checker uses a
rational bound above it (`Frame.rootUpQ`, within a relative `10⁻⁶`), so `upper` is slightly
above the factor of the mechanism. Shear does no work in the mechanisms.

## Tags

certificate, frame, plastic collapse, static theorem, mechanism, load factor, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) `frame-collapse` certificate. -/
structure FrameCollapseLit where
  /-- Must be `"frame-collapse"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Load pattern of the nodes. -/
  loads : Array (Array RatLit)
  /-- Reactions of the nodes, under `factor` times the pattern. -/
  reactions : Array (Array RatLit)
  /-- Supports. -/
  supports : Array FrameSupportLit
  /-- Members, with their forces under `factor` times the pattern. -/
  members : Array FrameMemberLit
  /-- Static load factor. -/
  factor : RatLit
  /-- Load factor required. -/
  required : RatLit
  /-- Velocities of the nodes in the mechanism: horizontal, vertical, rotation. -/
  motion : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A verified `frame-collapse` certificate. -/
structure VerifiedFrameCollapse where
  /-- The frame, in equilibrium with `μ × pattern` plus reactions, within its strengths. -/
  frame : VerifiedFrame
  /-- Static load factor. -/
  μ : Rat
  /-- Required load factor. -/
  req : Rat
  /-- Load pattern. -/
  pattern : Fin frame.n → Fin 3 → Rat
  /-- Velocities of the mechanism. -/
  motion : Fin frame.n → Fin 3 → Rat
  /-- Bounds above the lengths of the members. -/
  lenUp : Fin frame.m → Rat
  /-- The loads are `μ` times the pattern. -/
  scaled : ∀ i k, frame.load i k = μ * pattern i k
  /-- **Proof** of `0 ≤ req ≤ μ`. -/
  required : 0 ≤ req ∧ req ≤ μ
  /-- **Proof** that the mechanism does not move restrained directions. -/
  fixed : ∀ i k, frame.restrained i k = true → motion i k = 0
  /-- **Proof** that the pattern does positive work on the mechanism. -/
  positive : 0 < Frame.workQ motion pattern
  /-- **Proof** that `lenUp` bounds the lengths. -/
  lengths : ∀ j, frame.frame.lenSq j ≤ lenUp j ^ 2 ∧ 0 ≤ lenUp j

/-- The factor of the mechanism (rounded up): an upper bound of the collapse factor. -/
def VerifiedFrameCollapse.upper (V : VerifiedFrameCollapse) : Rat :=
  (List.ofFn fun j => V.frame.frame.dissUpQ V.motion V.frame.capacity (V.lenUp j) j).sum /
    Frame.workQ V.motion V.pattern

/-- Validate a raw `frame-collapse` certificate. -/
def verifyFrameCollapse (c : FrameCollapseLit) : Except String VerifiedFrameCollapse := do
  unless c.kind = "frame-collapse" do
    throw s!"kind: expected \"frame-collapse\", got \"{c.kind}\""
  checkVector "factor, required" #[c.factor, c.required] 2
  let μ := c.factor.toRat
  let req := c.required.toRat
  let V ← verifyFrameAt ⟨"frame", c.coords, c.loads, c.reactions, c.supports, c.members⟩ μ
  checkMatrix "motion" c.motion V.n 3
  let p : Fin V.n → Fin 3 → Rat := fun i k => entry c.loads i k
  let v : Fin V.n → Fin 3 → Rat := fun i k => entry c.motion i k
  let U : Fin V.m → Rat := fun j => Frame.rootUpQ (V.frame.lenSq j)
  if hs : ∀ i k, V.load i k = μ * p i k then
    if hr : 0 ≤ req ∧ req ≤ μ then
      if hf : ∀ i k, V.restrained i k = true → v i k = 0 then
        if hp : 0 < Frame.workQ v p then
          if hl : ∀ j, V.frame.lenSq j ≤ U j ^ 2 ∧ 0 ≤ U j then
            pure ⟨V, μ, req, p, v, U, hs, hr, hf, hp, hl⟩
          else throw "internal error: a bound of a member length is too low"
        else throw s!"motion: the load pattern must do positive work on the mechanism (it \
          does {showShort (Frame.workQ v p)})"
      else
        let bad := (List.finRange V.n).find? fun i =>
          (List.finRange 3).any fun k => V.restrained i k && v i k != 0
        throw s!"motion: node {(bad.map (·.val)).getD 0} moves in a direction its support \
          restrains"
    else
      if req < 0 then throw "required: must not be negative"
      throw s!"the static factor {showDec μ 4} is below the required {showDec req 4}"
  else throw "internal error: the loads are not the factor times the pattern"

/-- `verifyFrameCollapse` of a certificate's JSON value. -/
def verifyFrameCollapseOfJson (j : Json) : Except String VerifiedFrameCollapse := do
  let c ← fromJson? (α := FrameCollapseLit) j
  verifyFrameCollapse c

/-- Parse a JSON string and `verifyFrameCollapse` it. -/
def verifyFrameCollapseJson (s : String) : Except String VerifiedFrameCollapse := do
  let j ← Json.parse s
  verifyFrameCollapseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilFrameCollapse

open Englib.Run Englib.Cert

/-- Checks `frame-collapse` certificates. -/
def checkFrameCollapse : KindCheck := .json fun j => do
  let V ← verifyFrameCollapseOfJson j
  pure ("carries-required",
    s!"  (collapse factor between {showDec V.μ 4} and {showDecUp V.upper 4}, \
      {V.frame.m} members; ",
    ["ductile members and joints, with the strengths given",
      "a convex yield set of each section through the axial and bending strengths",
      "buckling, deflections and second-order effects are checked elsewhere"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frame-collapse", check := checkFrameCollapse }]

end Englib.Cert.Kinds.CivilFrameCollapse
