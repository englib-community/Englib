/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Ductile.Defs

/-!
# Robust plane frames: alternate load paths and capacity design (JSON)

Two certificate kinds about how a plane frame fails, not only whether it is strong enough:

* `frame-removal`: the frame stands without a member (a column hit by a vehicle, a bracing
  lost), scenario by scenario. For each scenario, the removed members carry no force and the
  others balance the scenario's loads within their strengths; by the static theorem
  (`Frame.static_without`), no mechanism of the damaged frame collapses.

  ```json
  { "kind": "frame-removal", "coords": [], "supports": [],
    "members": [{"u": 0, "v": 1, "axial": {}, "shear": {}, "bending": {}}],
    "scenarios": [{"name": "", "removed": [0], "loads": [], "reactions": [],
                   "forces": [{"fx": {}, "fy": {}, "ms": {}, "me": {}, "bound": {}}]}] }
  ```

* `frame-ductile`: capacity design. Every member's shear strength carries the shear of its two
  ends at `overstrength` times their bending strength, and at each listed joint the columns are
  stronger in bending than the beams by `ratio`.

  ```json
  { "kind": "frame-ductile", "coords": [],
    "members": [{"u": 0, "v": 1, "axial": {}, "shear": {}, "bending": {}}],
    "overstrength": {}, "joints": [{"node": 1, "columns": [0], "beams": [1], "ratio": {}}] }
  ```

## Main definitions

* `Cert.FrameRemovalLit`, `Cert.VerifiedFrameRemoval`, `Cert.verifyFrameRemovalJson`.
* `Cert.FrameDuctileLit`, `Cert.VerifiedFrameDuctile`, `Cert.verifyFrameDuctileJson`.

## Main statements

In `Englib.Cert.Civil.Frame.Robust.Meaning`:

* `Cert.RemovalScenario.static`: **the frame without the removed members does not collapse**
  under the scenario's loads.
* `Cert.VerifiedFrameDuctile.shear_le`: **shear never reaches its strength before bending**.
* `Cert.VerifiedFrameDuctile.joint_columns`: **the columns at a joint stay below `γ / ρ` of
  their bending strength** while the beams are within `γ` times theirs.

## Implementation notes

The loads of a scenario (the accidental combination, a factor for sudden removal), the
overstrength factor and the column-to-beam ratio come from a design code, cited; which
scenarios must be considered is the code's, and that the list is complete is evidence.

## Tags

certificate, frame, robustness, alternate load path, progressive collapse, capacity design,
ductility, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A member with its strengths (raw). -/
structure FrameStrengthLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Axial strength. -/
  axial : RatLit
  /-- Shear strength. -/
  shear : RatLit
  /-- Bending strength. -/
  bending : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- The forces of a member in one scenario (raw). -/
structure FrameForceLit where
  /-- Horizontal force at the start. -/
  fx : RatLit
  /-- Vertical force at the start. -/
  fy : RatLit
  /-- Moment at the start. -/
  ms : RatLit
  /-- Moment at the end. -/
  me : RatLit
  /-- Bound of the axial force (checked). -/
  bound : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A removal scenario (raw). -/
structure RemovalScenarioLit where
  /-- Name, for messages. -/
  name : String
  /-- Indices of the members removed. -/
  removed : Array Nat
  /-- Loads of the nodes in this scenario. -/
  loads : Array (Array RatLit)
  /-- Reactions of the nodes. -/
  reactions : Array (Array RatLit)
  /-- Forces of every member (zero for the removed ones). -/
  forces : Array FrameForceLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `frame-removal` certificate. -/
structure FrameRemovalLit where
  /-- Must be `"frame-removal"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Supports. -/
  supports : Array FrameSupportLit
  /-- Members of the intact frame. -/
  members : Array FrameStrengthLit
  /-- Removal scenarios. -/
  scenarios : Array RemovalScenarioLit
  deriving FromJson, ToJson, Repr

/-- A verified scenario: the frame (all members) with the removed ones carrying nothing. -/
structure RemovalScenario where
  /-- Name. -/
  name : String
  /-- The frame in this scenario. -/
  frame : VerifiedFrame
  /-- The members removed. -/
  removed : Fin frame.m → Bool
  /-- **Proof** that the removed members carry no force. -/
  zero : ∀ j, removed j = true →
    frame.state.fx j = 0 ∧ frame.state.fy j = 0 ∧ frame.state.ms j = 0 ∧ frame.state.me j = 0

/-- A verified `frame-removal` certificate. -/
structure VerifiedFrameRemoval where
  /-- Number of members of the intact frame. -/
  m : Nat
  /-- The scenarios, each verified. -/
  scenarios : List RemovalScenario

/-- A member's forces read from a literal. -/
def FrameForceLit.isZero (f : FrameForceLit) : Bool :=
  f.fx.toRat == 0 && f.fy.toRat == 0 && f.ms.toRat == 0 && f.me.toRat == 0

/-- Verify one scenario. -/
def verifyRemovalScenario (c : FrameRemovalLit) (k : Nat) (sc : RemovalScenarioLit) :
    Except String RemovalScenario := do
  let m := c.members.size
  let w := s!"scenarios[{k}] \"{sc.name}\""
  unless sc.forces.size = m do throw s!"{w}: expected forces of {m} members"
  for j in sc.removed do
    unless j < m do throw s!"{w}: removed member {j} out of range ({m} members)"
    unless sc.forces[j]!.isZero do
      throw s!"{w}: removed member {j} must carry no force"
  let members : Array FrameMemberLit := (c.members.zip sc.forces).map fun (b, f) =>
    { u := b.u, v := b.v, fx := f.fx, fy := f.fy, ms := f.ms, me := f.me, axial := b.axial,
      shear := b.shear, bending := b.bending, bound := f.bound }
  let V ← (verifyFrameAt ⟨"frame", c.coords, sc.loads, sc.reactions, c.supports, members⟩ 1)
    |>.mapError fun e => s!"{w}: {e}"
  let mut rm : Array Bool := Array.replicate m false
  for j in sc.removed do rm := rm.set! j true
  let removed : Fin V.m → Bool := fun j => rm.getD j.val false
  if h : ∀ j, removed j = true →
      V.state.fx j = 0 ∧ V.state.fy j = 0 ∧ V.state.ms j = 0 ∧ V.state.me j = 0 then
    pure ⟨sc.name, V, removed, h⟩
  else throw s!"{w}: a removed member carries a force"

/-- Validate a raw `frame-removal` certificate. -/
def verifyFrameRemoval (c : FrameRemovalLit) : Except String VerifiedFrameRemoval := do
  unless c.kind = "frame-removal" do
    throw s!"kind: expected \"frame-removal\", got \"{c.kind}\""
  if c.scenarios.size = 0 then throw "scenarios: none given"
  let mut out : List RemovalScenario := []
  for sc in c.scenarios, k in [0:c.scenarios.size] do
    out := out ++ [← verifyRemovalScenario c k sc]
  pure ⟨c.members.size, out⟩

/-- `verifyFrameRemoval` of a certificate's JSON value. -/
def verifyFrameRemovalOfJson (j : Json) : Except String VerifiedFrameRemoval := do
  let c ← fromJson? (α := FrameRemovalLit) j
  verifyFrameRemoval c

/-- Parse a JSON string and `verifyFrameRemoval` it. -/
def verifyFrameRemovalJson (s : String) : Except String VerifiedFrameRemoval := do
  let j ← Json.parse s
  verifyFrameRemovalOfJson j

/-- A joint (raw). -/
structure FrameJointLit where
  /-- The node. -/
  node : Nat
  /-- Indices of the columns at the node. -/
  columns : Array Nat
  /-- Indices of the beams at the node. -/
  beams : Array Nat
  /-- Required ratio of column to beam bending strength. -/
  ratio : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `frame-ductile` certificate. -/
structure FrameDuctileLit where
  /-- Must be `"frame-ductile"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Members with their strengths. -/
  members : Array FrameStrengthLit
  /-- Overstrength factor `γ`. -/
  overstrength : RatLit
  /-- Joints to check. -/
  joints : Array FrameJointLit
  deriving FromJson, ToJson, Repr

/-- A verified `frame-ductile` certificate. -/
structure VerifiedFrameDuctile where
  /-- Number of nodes. -/
  n : Nat
  /-- Number of members. -/
  m : Nat
  /-- The frame. -/
  frame : Frame n m
  /-- Strengths (the bound of the axial force is not used). -/
  capacity : Frame.Capacity m
  /-- Overstrength factor. -/
  γ : Rat
  /-- Joints: node, columns, beams, ratio. -/
  joints : Array (Fin n × List (Fin m) × List (Fin m) × Rat)
  /-- **Proof** that the overstrength factor is not negative. -/
  nonneg : 0 ≤ γ
  /-- **Proof** of the shear check of every member. -/
  shear : ∀ j, frame.ShearFirstQ capacity γ j
  /-- **Proof** of every joint. -/
  joint : ∀ J ∈ joints, frame.JointOKQ capacity J.1 J.2.1 J.2.2.1 J.2.2.2

/-- Validate a raw `frame-ductile` certificate. -/
def verifyFrameDuctile (c : FrameDuctileLit) : Except String VerifiedFrameDuctile := do
  unless c.kind = "frame-ductile" do
    throw s!"kind: expected \"frame-ductile\", got \"{c.kind}\""
  let n := c.coords.size
  let m := c.members.size
  checkMatrix "coords" c.coords n 2
  if m = 0 then throw "members: none given"
  for e in c.members, j in [0:m] do
    checkVector s!"members[{j}]" #[e.axial, e.shear, e.bending] 3
  checkVector "overstrength" #[c.overstrength] 1
  if hu : ∀ j : Fin m, c.members[j].u < n ∧ c.members[j].v < n then
    let F : Frame n m :=
      { x := fun i => entry c.coords i 0
        y := fun i => entry c.coords i 1
        start := fun j => ⟨c.members[j].u, (hu j).1⟩
        stop := fun j => ⟨c.members[j].v, (hu j).2⟩ }
    let cap : Frame.Capacity m :=
      { axial := fun j => c.members[j].axial.toRat
        shear := fun j => c.members[j].shear.toRat
        bending := fun j => c.members[j].bending.toRat
        bound := fun _ => 0 }
    let γ := c.overstrength.toRat
    if hg : 0 ≤ γ then
      let idx (w : String) (a : Array Nat) : Except String (List (Fin m)) :=
        a.toList.mapM fun j => if h : j < m then pure ⟨j, h⟩ else
          throw s!"{w}: member {j} out of range ({m} members)"
      let mut js : Array (Fin n × List (Fin m) × List (Fin m) × Rat) := #[]
      -- the joint at each node (`c.joints.size` where there is none)
      let mut jointAt : Array Nat := Array.replicate n c.joints.size
      for J in c.joints, k in [0:c.joints.size] do
        checkVector s!"joints[{k}].ratio" #[J.ratio] 1
        if h : J.node < n then
          if jointAt.getD J.node 0 < c.joints.size then
            throw s!"joints[{k}]: node {J.node} has another joint"
          js := js.push (⟨J.node, h⟩, ← idx s!"joints[{k}]" J.columns,
            ← idx s!"joints[{k}]" J.beams, J.ratio.toRat)
          jointAt := jointAt.set! J.node k
        else throw s!"joints[{k}]: node {J.node} out of range ({n} nodes)"
      let jointOf : Fin n → Nat := fun i => jointAt.getD i 0
      if hs : ∀ j, F.ShearFirstQ cap γ j then
        if hj : (∀ J ∈ js, F.JointLocalQ cap J.1 J.2.1 J.2.2.1 J.2.2.2) ∧
            F.JointsComplete js jointOf then
          pure ⟨n, m, F, cap, γ, js, hg, hs, F.jointOK_of hj.1 hj.2⟩
        else
          for J in js, k in [0:js.size] do
            let (i, cols, beams, ρ) := J
            unless decide (F.JointLocalQ cap i cols beams ρ) do
              let w := s!"joints[{k}] (node {i.val})"
              unless decide (0 < ρ) do throw s!"{w}: the ratio must be positive"
              let sc := (cols.map cap.bending).sum
              let sb := (beams.map cap.bending).sum
              unless decide (ρ * sb ≤ sc) do
                throw s!"{w}: the columns' bending strengths add up to {showShort sc}, below \
                  {showShort ρ} × the beams' {showShort sb} = {showShort (ρ * sb)}: the columns \
                  may yield before the beams"
              throw s!"{w}: the columns and beams listed must be members at the node, each listed \
                once"
          for j in List.finRange m do
            for i in [F.start j, F.stop j] do
              if let some (i', cols, beams, _) := js[jointOf i]? then
                if i' = i && !(cols.contains j || beams.contains j) then
                  throw s!"joints[{jointOf i}] (node {i.val}): members[{j.val}] is at the node \
                    but is listed neither as a column nor as a beam"
          throw "joints: a member at a joint is not listed there"
      else
        for j in List.finRange m do
          unless decide (F.ShearFirstQ cap γ j) do
            let w := s!"members[{j.val}]"
            unless decide (0 < F.lenSq j) do throw s!"{w}: its length is zero"
            unless decide (0 ≤ γ ∧ 0 ≤ cap.shear j ∧ 0 ≤ cap.bending j) do
              throw s!"{w}: a strength or the overstrength factor is negative"
            let need := 2 * γ * cap.bending j
            throw s!"{w}: its shear strength {showShort (cap.shear j)} times its length must be \
              at least 2 × overstrength × bending strength = {showShort need} (it is about \
              {showShort (cap.shear j * ((Nat.sqrt (F.lenSq j * 1000000).floor.toNat : Nat) : Rat)
                / 1000)}): it may break in shear before it yields in bending"
        throw "members: a shear check fails"
    else throw "overstrength: must not be negative"
  else throw s!"members: a node is out of range (n = {n})"

/-- `verifyFrameDuctile` of a certificate's JSON value. -/
def verifyFrameDuctileOfJson (j : Json) : Except String VerifiedFrameDuctile := do
  let c ← fromJson? (α := FrameDuctileLit) j
  verifyFrameDuctile c

/-- Parse a JSON string and `verifyFrameDuctile` it. -/
def verifyFrameDuctileJson (s : String) : Except String VerifiedFrameDuctile := do
  let j ← Json.parse s
  verifyFrameDuctileOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilFrameRobust

open Englib.Run Englib.Cert

/-- Checks `frame-removal` certificates. -/
def checkFrameRemoval : KindCheck := .json fun j => do
  let V ← verifyFrameRemovalOfJson j
  pure ("stands",
    s!"  ({V.scenarios.length} scenarios, the frame stands in each by the static theorem: \
      {", ".intercalate (V.scenarios.map (·.name))}; ",
    ["ductile members and joints, with the strengths given",
      "the scenarios and their loads (accidental combination, sudden removal) from a cited code",
      "buckling, deflections and second-order effects are checked elsewhere"])

/-- Checks `frame-ductile` certificates. -/
def checkFrameDuctile : KindCheck := .json fun j => do
  let V ← verifyFrameDuctileOfJson j
  pure ("ductile",
    s!"  (every one of {V.m} members yields in bending before its shear strength is reached, \
      with overstrength {showShort V.γ}; {V.joints.size} joints with stronger columns; ",
    ["the overstrength factor and the column-to-beam ratio from a cited code or tests",
      "real strengths within the overstrength of the nominal ones",
      "joints and connections, and axial force reducing the columns' bending strength"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frame-removal", check := checkFrameRemoval },
  { kind := "frame-ductile", check := checkFrameDuctile }]

end Englib.Cert.Kinds.CivilFrameRobust
