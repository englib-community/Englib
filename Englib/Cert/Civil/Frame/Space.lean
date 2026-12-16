/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Space

/-!
# Space frame certificates (JSON)

A `space-frame` certificate gives a frame in three dimensions, its loads, reactions and member
forces, and the strength of every member in its own axes:

```json
{ "kind": "space-frame", "coords": [[{}, {}, {}]],
  "loads": [[{}, {}, {}, {}, {}, {}]], "reactions": [[{}, {}, {}, {}, {}, {}]],
  "supports": [{"node": 0, "restrained": [true, true, true, true, true, true]}],
  "members": [{"u": 0, "v": 1, "orient": [{}, {}, {}],
               "f": [{}, {}, {}], "ms": [{}, {}, {}], "me": [{}, {}, {}],
               "axial": {}, "shear2": {}, "shear3": {}, "torsion": {},
               "bending2": {}, "bending3": {}, "boundN": {}, "bound2": {}, "bound3": {}}] }
```

## Main definitions

* `Cert.SpaceFrameLit`, `Cert.VerifiedSpaceFrame`, `Cert.verifySpaceFrameJson`.

## Main statements

* `Cert.VerifiedSpaceFrame.force`, `moment`: loads and reactions balance (forces, and moments
  about the origin), in each direction.
* `Cert.VerifiedSpaceFrame.strength`: the strength holds everywhere in every member.

## Implementation notes

Rows of `loads` and `reactions` are the force along x, y, z, then the moment about x, y, z
(right-handed). `f`, `ms` and `me` act on the member, in the global axes: `f` at its start (the
force at its end is `−f`), `ms` at its start and `me` at its end. `orient` is the member's second
axis `e₂` (perpendicular to it); `shear2` and `bending2` refer to `e₂`, `shear3` and `bending3`
to `e₃ = d × e₂`. `boundN`, `bound2` and `bound3` are the solver's bounds of the axial force and
of the bending moments at both ends: they are checked. Reactions act only where a support
restrains the node.

## Tags

certificate, space frame, equilibrium, JSON
-/

@[expose] public section

open Finset Englib.Run

namespace Englib.Cert

/-- One member of a space frame (raw). -/
structure SpaceMemberLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Second axis of the cross-section, perpendicular to the member. -/
  orient : Array RatLit
  /-- Force at the start (global axes). -/
  f : Array RatLit
  /-- Moment at the start (global axes). -/
  ms : Array RatLit
  /-- Moment at the end (global axes). -/
  me : Array RatLit
  /-- Axial strength. -/
  axial : RatLit
  /-- Shear strength along the second axis. -/
  shear2 : RatLit
  /-- Shear strength along the third axis. -/
  shear3 : RatLit
  /-- Torsional strength. -/
  torsion : RatLit
  /-- Bending strength about the second axis. -/
  bending2 : RatLit
  /-- Bending strength about the third axis. -/
  bending3 : RatLit
  /-- Bound of the axial force. -/
  boundN : RatLit
  /-- Bound of the bending moment about the second axis, at both ends. -/
  bound2 : RatLit
  /-- Bound of the bending moment about the third axis, at both ends. -/
  bound3 : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) space frame certificate. -/
structure SpaceFrameLit where
  /-- Must be `"space-frame"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Loads of the nodes (three forces, three moments). -/
  loads : Array (Array RatLit)
  /-- Reactions of the nodes (three forces, three moments). -/
  reactions : Array (Array RatLit)
  /-- Supports (six flags each). -/
  supports : Array FrameSupportLit
  /-- Members. -/
  members : Array SpaceMemberLit
  deriving FromJson, ToJson, Repr

/-- A verified space frame certificate. -/
structure VerifiedSpaceFrame where
  /-- Number of nodes. -/
  n : ℕ
  /-- Number of members. -/
  m : ℕ
  /-- The frame. -/
  frame : SpaceFrame n m
  /-- Forces and moments. -/
  state : SpaceFrame.State n m
  /-- Loads (forces, then moments). -/
  load : Fin n → Fin 6 → ℚ
  /-- Reactions. -/
  reaction : Fin n → Fin 6 → ℚ
  /-- Restrained directions. -/
  restrained : Fin n → Fin 6 → Bool
  /-- Strengths. -/
  capacity : SpaceFrame.Capacity m
  /-- Each node carries its load and its reaction. -/
  applied : ∀ i (k : Fin 3), state.p i k = load i (Fin.castAdd 3 k) + reaction i (Fin.castAdd 3 k) ∧
    state.pm i k = load i (Fin.natAdd 3 k) + reaction i (Fin.natAdd 3 k)
  /-- Reactions act only at supports. -/
  admissible : ∀ i k, restrained i k = false → reaction i k = 0
  /-- **Proof** of equilibrium. -/
  equilibrium : frame.Equilibrium state
  /-- **Proof** of strength. -/
  strong : frame.StrengthOK state capacity

namespace VerifiedSpaceFrame

/-- Loads and reactions balance in each direction `k`. -/
theorem force (V : VerifiedSpaceFrame) (k : Fin 3) :
    ∑ i, (V.load i (Fin.castAdd 3 k) + V.reaction i (Fin.castAdd 3 k)) = 0 := by
  rw [← V.equilibrium.force k]
  exact sum_congr rfl fun i _ => (V.applied i k).1.symm

/-- Moments of loads and reactions balance about the origin, in each direction `k`. -/
theorem moment (V : VerifiedSpaceFrame) (k : Fin 3) :
    ∑ i, (V.state.pm i k + Vec3.cross (V.frame.pos i) (V.state.p i) k) = 0 :=
  V.equilibrium.moment k

/-- **Strength everywhere in every member.** -/
theorem strength (V : VerifiedSpaceFrame) (j : Fin V.m) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |V.frame.axial V.state j| / V.capacity.axial j +
        |V.frame.moment2 V.state j t| / V.capacity.bending2 j +
        |V.frame.moment3 V.state j t| / V.capacity.bending3 j ≤ 1 ∧
      |V.frame.shear2 V.state j| ≤ V.capacity.shear2 j ∧
      |V.frame.shear3 V.state j| ≤ V.capacity.shear3 j ∧
      |V.frame.torque V.state j t| ≤ V.capacity.torsion j :=
  V.frame.strength V.equilibrium V.strong j h0 h1

end VerifiedSpaceFrame

/-- A difference for a message: exact when short, else rounded. -/
def diffText (q : ℚ) : String :=
  let e := toString q
  if e.length ≤ 40 then s!"exactly {e}" else s!"about {showShort q}"

/-- Names of the three directions. -/
def axisName (k : Fin 3) : String := #["x", "y", "z"].getD k.val "?"

open Vec3 in
/-- Why one member fails its strength check, with a fix (for messages only). -/
def spaceMemberWhy {n m : ℕ} (f : SpaceFrame n m) (st : SpaceFrame.State n m)
    (cap : SpaceFrame.Capacity m) (j : Fin m) : String := Id.run do
  let w := s!"members[{j.val}]"
  -- a square root rounded up to 3 decimals (for messages only)
  let rootUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 1000000).ceil.toNat + 1 : ℕ) : ℚ) / 1000
  let d := f.d j
  let o := f.orient j
  if ¬ decide (0 < normSq d) then return s!"{w}: its length is zero"
  if dot d o ≠ 0 then
    return s!"{w}: orient is not perpendicular to the member (their dot product is \
      {showShort (dot d o)}); give a second axis e2 with e2 · d = 0"
  if ¬ decide (0 < normSq o) then return s!"{w}: orient is zero"
  unless decide (0 < cap.axial j ∧ 0 < cap.bending2 j ∧ 0 < cap.bending3 j) do
    return s!"{w}: the axial and bending strengths must be positive"
  unless decide (0 ≤ cap.shear2 j ∧ 0 ≤ cap.shear3 j ∧ 0 ≤ cap.torsion j ∧
      0 ≤ cap.boundN j ∧ 0 ≤ cap.bound2 j ∧ 0 ≤ cap.bound3 j) do
    return s!"{w}: a shear or torsional strength, or a bound, is negative"
  let size (v e : Vec3) : ℚ := rootUp (dot v e ^ 2 / normSq e)
  let checks : List (Vec3 × Vec3 × ℚ × String × String) :=
    [(st.f j, d, cap.boundN j, "the axial force", "boundN"),
     (st.f j, o, cap.shear2 j, "the shear force along e2", "shear2"),
     (st.f j, f.e3 j, cap.shear3 j, "the shear force along e3", "shear3"),
     (st.ms j, d, cap.torsion j, "the torque at its start", "torsion"),
     (st.me j, d, cap.torsion j, "the torque at its end", "torsion"),
     (st.ms j, o, cap.bound2 j, "the bending moment about e2 at its start", "bound2"),
     (st.me j, o, cap.bound2 j, "the bending moment about e2 at its end", "bound2"),
     (st.ms j, f.e3 j, cap.bound3 j, "the bending moment about e3 at its start", "bound3"),
     (st.me j, f.e3 j, cap.bound3 j, "the bending moment about e3 at its end", "bound3")]
  for (v, e, b, what, field) in checks do
    unless decide (SpaceFrame.CompLE v e b) do
      return s!"{w}: {what} is up to about {showShort (size v e)}, but {field} is \
        {showShort b}. Fix: {field} of at least {showShort (size v e)}"
  let use := cap.boundN j / cap.axial j + cap.bound2 j / cap.bending2 j +
    cap.bound3 j / cap.bending3 j
  return s!"{w}: axial force and bending together use {showShort ((use * 1000).ceil / 10)}% \
    of its strength (boundN/axial + bound2/bending2 + bound3/bending3; the limit is 100%). \
    Fix: a section about {showShort ((use * 1000).ceil / 1000)} times stronger"

/-- Validate a raw space frame certificate. -/
def verifySpaceFrame (c : SpaceFrameLit) : Except String VerifiedSpaceFrame := do
  unless c.kind = "space-frame" do throw s!"kind: expected \"space-frame\", got \"{c.kind}\""
  let n := c.coords.size
  let m := c.members.size
  checkMatrix "coords" c.coords n 3
  checkMatrix "loads" c.loads n 6
  checkMatrix "reactions" c.reactions n 6
  if m = 0 then throw "members: none given"
  for e in c.members, j in [0:m] do
    for (name, a) in [("orient", e.orient), ("f", e.f), ("ms", e.ms), ("me", e.me)] do
      checkVector s!"members[{j}].{name}" a 3
    checkVector s!"members[{j}]" #[e.axial, e.shear2, e.shear3, e.torsion, e.bending2,
      e.bending3, e.boundN, e.bound2, e.bound3] 9
  for s in c.supports, j in [0:c.supports.size] do
    unless s.node < n do throw s!"supports[{j}]: node {s.node} out of range (n = {n})"
    unless s.restrained.size = 6 do throw s!"supports[{j}]: expected 6 restraint flags"
  if hu : ∀ j : Fin m, c.members[j].u < n ∧ c.members[j].v < n then
    let f : SpaceFrame n m :=
      { pos := fun i k => entry c.coords i k
        start := fun j => ⟨c.members[j].u, (hu j).1⟩
        stop := fun j => ⟨c.members[j].v, (hu j).2⟩
        orient := fun j k => vecEntry c.members[j].orient k }
    let load : Fin n → Fin 6 → ℚ := fun i k => entry c.loads i k
    let reaction : Fin n → Fin 6 → ℚ := fun i k => entry c.reactions i k
    let restrained : Fin n → Fin 6 → Bool := fun i k =>
      c.supports.any fun s => s.node == i.val && s.restrained.getD k.val false
    let st : SpaceFrame.State n m :=
      { f := fun j k => vecEntry c.members[j].f k
        ms := fun j k => vecEntry c.members[j].ms k
        me := fun j k => vecEntry c.members[j].me k
        p := fun i k => load i (Fin.castAdd 3 k) + reaction i (Fin.castAdd 3 k)
        pm := fun i k => load i (Fin.natAdd 3 k) + reaction i (Fin.natAdd 3 k) }
    let cap : SpaceFrame.Capacity m :=
      { axial := fun j => c.members[j].axial.toRat
        shear2 := fun j => c.members[j].shear2.toRat
        shear3 := fun j => c.members[j].shear3.toRat
        torsion := fun j => c.members[j].torsion.toRat
        bending2 := fun j => c.members[j].bending2.toRat
        bending3 := fun j => c.members[j].bending3.toRat
        boundN := fun j => c.members[j].boundN.toRat
        bound2 := fun j => c.members[j].bound2.toRat
        bound3 := fun j => c.members[j].bound3.toRat }
    if ha : ∀ i k, restrained i k = false → reaction i k = 0 then
      if he : f.Equilibrium st then
        if hs : f.StrengthOK st cap then
          pure ⟨n, m, f, st, load, reaction, restrained, cap, fun _ _ => ⟨rfl, rfl⟩, ha, he, hs⟩
        else
          let j := (List.finRange m).find? fun j => ¬ decide (f.MemberOK st cap j)
          throw ((j.map (spaceMemberWhy f st cap)).getD "the strength check fails")
      else
        let pairs := (List.finRange m).flatMap fun j => (List.finRange 3).map fun k => (j, k)
        let mem := pairs.find? fun (j, k) =>
          st.ms j k + st.me j k ≠ Vec3.cross (f.d j) (st.f j) k
        let nodes := (List.finRange n).flatMap fun i => (List.finRange 3).map fun k => (i, k)
        let node (what : String) (a b : Fin m → Fin 3 → ℚ) (p : Fin n → Fin 3 → ℚ) :
            Option String :=
          (nodes.find? fun (i, k) => f.taken (a · k) (b · k) i ≠ p i k) |>.map fun (i, k) =>
            s!"node {i.val}: the {what} {axisName k} do not balance. The members take \
              {showShort (f.taken (a · k) (b · k) i)}, but the load plus the reaction there \
              is {showShort (p i k)} (they differ by \
              {diffText (f.taken (a · k) (b · k) i - p i k)})"
        let first := (mem.map fun (j, k) => s!"members[{j.val}]: its end moments about \
            {axisName k} do not balance its forces (ms + me = {showShort (st.ms j k + st.me j k)}, \
            but (d × f) = {showShort (Vec3.cross (f.d j) (st.f j) k)}; they differ by \
            {diffText (st.ms j k + st.me j k - Vec3.cross (f.d j) (st.f j) k)})") <|>
          node "forces along" st.f (fun j k => -st.f j k) st.p <|>
          node "moments about" st.ms st.me st.pm
        throw (first.getD "equilibrium fails at a member or a node")
    else
      let bad := (List.finRange n).flatMap (fun i => (List.finRange 6).map fun k => (i, k))
        |>.find? fun (i, k) => restrained i k = false ∧ reaction i k ≠ 0
      throw <| (bad.map fun (i, k) => s!"reactions[{i.val}][{k.val}]: a reaction of \
        {showShort (reaction i k)} acts where no support restrains the node").getD
        "reactions: a reaction acts where no support restrains the node"
  else throw s!"members: a node is out of range (n = {n})"

/-- Parse a JSON string and `verifySpaceFrame` it. -/
def verifySpaceFrameJson (s : String) : Except String VerifiedSpaceFrame := do
  let j ← Json.parse s
  let c ← fromJson? (α := SpaceFrameLit) j
  verifySpaceFrame c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilFrameSpace

open Englib.Run Englib.Cert

/-- Checks `space-frame` certificates. -/
def checkSpaceFrame : KindCheck := .simple fun contents => do
  let V ← verifySpaceFrameJson contents
  pure ("balanced-and-strong",
    s!"  (equilibrium of every member and node, six components each, and strength of \
      {V.m} members in their own axes; ",
    ["ductile members and joints (static theorem), or an elastic state",
      "the loads and strengths are the right ones, and the linear interaction of axial \
        force and the two bending moments is safe for these sections",
      "buckling (of members, lateral-torsional, local), warping, deflections and \
        second-order effects are checked elsewhere"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "space-frame", check := checkSpaceFrame }]

end Englib.Cert.Kinds.CivilFrameSpace
