/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Frame.Equilibrium

/-!
# Plane frame certificates (JSON)

A `frame` certificate gives a plane frame, its loads, reactions and member forces, and the
strength of every member:

```json
{ "kind": "frame", "coords": [[{}, {}]], "loads": [[{}, {}, {}]], "reactions": [[{}, {}, {}]],
  "supports": [{"node": 0, "restrained": [true, true, true]}],
  "members": [{"u": 0, "v": 1, "fx": {}, "fy": {}, "ms": {}, "me": {},
               "axial": {}, "shear": {}, "bending": {}, "bound": {}}] }
```

## Main definitions

* `Cert.FrameLit`, `Cert.VerifiedFrame`, `Cert.verifyFrameJson`.

## Main statements

* `Cert.VerifiedFrame.force_x`, `force_y`: loads and reactions balance.
* `Cert.VerifiedFrame.strength`: the strength holds everywhere in every member.

## Implementation notes

Rows of `loads` and `reactions` are horizontal force, vertical force and moment
(anticlockwise). `bound` is the solver's bound of the axial force of the member: it is
checked. Reactions act only where a support restrains the node.

## Tags

certificate, frame, equilibrium, JSON
-/

@[expose] public section

open Finset Englib.Run

namespace Englib.Cert

/-- One member of a frame (raw). -/
structure FrameMemberLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Horizontal force at the start. -/
  fx : RatLit
  /-- Vertical force at the start. -/
  fy : RatLit
  /-- Moment at the start. -/
  ms : RatLit
  /-- Moment at the end. -/
  me : RatLit
  /-- Axial strength. -/
  axial : RatLit
  /-- Shear strength. -/
  shear : RatLit
  /-- Bending strength. -/
  bending : RatLit
  /-- Bound of the axial force. -/
  bound : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One support of a frame (raw). -/
structure FrameSupportLit where
  /-- Supported node. -/
  node : Nat
  /-- Horizontal, vertical, rotation. -/
  restrained : Array Bool
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) frame certificate. -/
structure FrameLit where
  /-- Must be `"frame"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Loads of the nodes. -/
  loads : Array (Array RatLit)
  /-- Reactions of the nodes. -/
  reactions : Array (Array RatLit)
  /-- Supports. -/
  supports : Array FrameSupportLit
  /-- Members. -/
  members : Array FrameMemberLit
  deriving FromJson, ToJson, Repr

/-- A verified frame certificate. -/
structure VerifiedFrame where
  /-- Number of nodes. -/
  n : ℕ
  /-- Number of members. -/
  m : ℕ
  /-- The frame. -/
  frame : Frame n m
  /-- Forces and moments. -/
  state : Frame.State n m
  /-- Loads (horizontal, vertical, moment). -/
  load : Fin n → Fin 3 → ℚ
  /-- Reactions. -/
  reaction : Fin n → Fin 3 → ℚ
  /-- Restrained directions. -/
  restrained : Fin n → Fin 3 → Bool
  /-- Strengths. -/
  capacity : Frame.Capacity m
  /-- Each node carries its load and its reaction. -/
  applied : ∀ i, state.px i = load i 0 + reaction i 0 ∧ state.py i = load i 1 + reaction i 1 ∧
    state.pm i = load i 2 + reaction i 2
  /-- Reactions act only at supports. -/
  admissible : ∀ i k, restrained i k = false → reaction i k = 0
  /-- **Proof** of equilibrium. -/
  equilibrium : frame.Equilibrium state
  /-- **Proof** of strength. -/
  strong : frame.StrengthOK state capacity

namespace VerifiedFrame

/-- Horizontal loads and reactions balance. -/
theorem force_x (V : VerifiedFrame) : ∑ i, (V.load i 0 + V.reaction i 0) = 0 := by
  rw [← V.equilibrium.force_x]
  exact sum_congr rfl fun i _ => (V.applied i).1.symm

/-- Vertical loads and reactions balance. -/
theorem force_y (V : VerifiedFrame) : ∑ i, (V.load i 1 + V.reaction i 1) = 0 := by
  rw [← V.equilibrium.force_y]
  exact sum_congr rfl fun i _ => (V.applied i).2.1.symm

/-- **Strength everywhere in every member.** -/
theorem strength (V : VerifiedFrame) (j : Fin V.m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |V.frame.axial V.state j| / V.capacity.axial j +
      |V.frame.innerMoment V.state j t| / V.capacity.bending j ≤ 1 ∧
    |V.frame.shear V.state j| ≤ V.capacity.shear j :=
  V.frame.strength V.equilibrium V.strong j h0 h1

end VerifiedFrame

/-- Validate a raw frame certificate. -/
def verifyFrame (c : FrameLit) : Except String VerifiedFrame := do
  unless c.kind = "frame" do throw s!"kind: expected \"frame\", got \"{c.kind}\""
  let n := c.coords.size
  let m := c.members.size
  checkMatrix "coords" c.coords n 2
  checkMatrix "loads" c.loads n 3
  checkMatrix "reactions" c.reactions n 3
  if m = 0 then throw "members: none given"
  for e in c.members, j in [0:m] do
    checkVector s!"members[{j}]" #[e.fx, e.fy, e.ms, e.me, e.axial, e.shear, e.bending,
      e.bound] 8
  for s in c.supports, j in [0:c.supports.size] do
    unless s.node < n do throw s!"supports[{j}]: node {s.node} out of range (n = {n})"
    unless s.restrained.size = 3 do throw s!"supports[{j}]: expected 3 restraint flags"
  if hu : ∀ j : Fin m, c.members[j].u < n ∧ c.members[j].v < n then
    let f : Frame n m :=
      { x := fun i => entry c.coords i 0
        y := fun i => entry c.coords i 1
        start := fun j => ⟨c.members[j].u, (hu j).1⟩
        stop := fun j => ⟨c.members[j].v, (hu j).2⟩ }
    let load : Fin n → Fin 3 → ℚ := fun i k => entry c.loads i k
    let reaction : Fin n → Fin 3 → ℚ := fun i k => entry c.reactions i k
    let restrained : Fin n → Fin 3 → Bool := fun i k =>
      c.supports.any fun s => s.node == i.val && s.restrained.getD k.val false
    let st : Frame.State n m :=
      { fx := fun j => c.members[j].fx.toRat
        fy := fun j => c.members[j].fy.toRat
        ms := fun j => c.members[j].ms.toRat
        me := fun j => c.members[j].me.toRat
        px := fun i => load i 0 + reaction i 0
        py := fun i => load i 1 + reaction i 1
        pm := fun i => load i 2 + reaction i 2 }
    let cap : Frame.Capacity m :=
      { axial := fun j => c.members[j].axial.toRat
        shear := fun j => c.members[j].shear.toRat
        bending := fun j => c.members[j].bending.toRat
        bound := fun j => c.members[j].bound.toRat }
    if ha : ∀ i k, restrained i k = false → reaction i k = 0 then
      if he : f.Equilibrium st then
        -- a square root rounded up to 3 decimals (for messages only)
        let rootUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 1000000).ceil.toNat + 1 : ℕ) : ℚ) / 1000
        for j in List.finRange m do
          unless decide (f.MemberOK st cap j) do
            let w := s!"members[{j.val}]"
            unless decide (0 < f.lenSq j) do throw s!"{w}: its length is zero"
            unless decide (0 < cap.axial j ∧ 0 ≤ cap.shear j ∧ 0 < cap.bending j ∧
                0 ≤ cap.bound j) do
              throw s!"{w}: a strength is not positive (or the axial bound is negative)"
            let L2 := f.lenSq j
            let axial2 := (st.fx j * f.dx j + st.fy j * f.dy j) ^ 2 / L2
            unless decide (axial2 ≤ cap.bound j ^ 2) do
              throw s!"{w}: the axial force is up to about {showShort (rootUp axial2)}, but the \
                certificate says at most {showShort (cap.bound j)}. Fix: set that bound to at \
                least {showShort (rootUp axial2)}"
            let shear2 := (f.dx j * st.fy j - f.dy j * st.fx j) ^ 2 / L2
            unless decide (shear2 ≤ cap.shear j ^ 2) do
              let v := rootUp shear2
              throw s!"{w}: the shear force is up to about {showShort v}, above its shear \
                strength {showShort (cap.shear j)}{beyondText v (cap.shear j)}. Fix: a shear \
                strength of at least {showShort v}"
            for (endName, mo) in [("start", st.ms j), ("end", st.me j)] do
              let use := cap.bound j / cap.axial j + (if mo < 0 then -mo else mo) / cap.bending j
              unless decide (use ≤ 1) do
                throw s!"{w}: at its {endName}, axial force plus bending use \
                  {showShort ((use * 1000).ceil / 10)}% of its strength (the limit is 100%). \
                  Fix: a section about {showShort ((use * 1000).ceil / 1000)} times stronger in \
                  both axial force and bending"
            throw s!"{w}: the strength check fails"
        if hs : f.StrengthOK st cap then
          pure ⟨n, m, f, st, load, reaction, restrained, cap, fun _ => ⟨rfl, rfl, rfl⟩, ha, he, hs⟩
        else throw "internal error: the strength check fails"
      else
        let mem := (List.finRange m).find? fun j =>
          st.ms j + st.me j ≠ f.dx j * st.fy j - f.dy j * st.fx j
        let node (k : String) (a b : Fin m → ℚ) (p : Fin n → ℚ) :=
          (List.finRange n).find? (fun i => f.taken a b i ≠ p i) |>.map fun i =>
            s!"node {i.val}: the {k} do not balance. The members take \
              {showShort (f.taken a b i)}, but the load plus the reaction there is \
              {showShort (p i)}"
        let first := (mem.map fun j => s!"members[{j.val}]: its end moments do not balance \
            its forces (the moments add up to {showShort (st.ms j + st.me j)}, the forces \
            turn it by {showShort (f.dx j * st.fy j - f.dy j * st.fx j)})") <|>
          node "horizontal forces" st.fx (fun j => -st.fx j) st.px <|>
          node "vertical forces" st.fy (fun j => -st.fy j) st.py <|>
          node "moments" st.ms st.me st.pm
        throw (first.getD "equilibrium fails at a member or a node")
    else throw "reactions: a reaction acts where no support restrains the node"
  else throw s!"members: a node is out of range (n = {n})"

/-- Parse a JSON string and `verifyFrame` it. -/
def verifyFrameJson (s : String) : Except String VerifiedFrame := do
  let j ← Json.parse s
  let c ← fromJson? (α := FrameLit) j
  verifyFrame c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilFrameEquilibrium

open Englib.Run Englib.Cert

/-- Checks `frame` certificates. -/
def checkFrame : KindCheck := .custom fun kind contents report => do
  match verifyFrameJson contents with
  | .ok V =>
    let evidence := ["ductile members and joints (static theorem), or an elastic state",
      "the loads and strengths are the right ones",
      "buckling, deflections and second-order effects are checked elsewhere"]
    report true [("kind", kind), ("verdict", "balanced-and-strong"),
      ("nodes", V.n), ("members", V.m), ("evidenceNeeded", toJson evidence)]
      (s!"  (equilibrium and strength of {V.m} members; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frame", check := checkFrame }]

end Englib.Cert.Kinds.CivilFrameEquilibrium
