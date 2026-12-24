/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.Equilibrium.Defs
public import Englib.Core.Reliability.Hierarchy.Defs

/-!
# Plane frames: capacity design with demands proved from equilibrium: definitions

The definitions of `Englib.Civil.Frame.CapacityDesign` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Frame

variable {n m : Nat} (F : Frame n m)

/-- The loads of a frame: at each node and direction (`0` horizontal, `1` vertical, `2`
moment), either a support that takes any reaction (`restrained`), or a fixed load plus `nv`
variable load patterns, each times its factor (the lateral loads that push the frame until the
hinges form, whose size is not known in advance). -/
structure Loading (n : Nat) where
  /-- A support takes the reaction in this direction. -/
  restrained : Fin n → Fin 3 → Bool
  /-- Fixed load (gravity). -/
  fixed : Fin n → Fin 3 → Rat
  /-- Number of variable load patterns. -/
  nv : Nat
  /-- The load of each pattern for a factor of 1. -/
  pat : Fin nv → Fin n → Fin 3 → Rat

/-- Load plus reaction at node `i` in direction `k`. -/
def State.p (s : State n m) (i : Fin n) (k : Fin 3) : Rat :=
  match k with
  | 0 => s.px i
  | 1 => s.py i
  | 2 => s.pm i

/-- The node loads of `s` are those of the loading with the factors `lam`: fixed plus patterns
wherever there is no support. -/
def Loaded (L : Loading n) (s : State n m) (lam : Fin L.nv → Rat) : Prop :=
  ∀ i k, L.restrained i k = false →
    s.p i k = L.fixed i k + ((List.finRange L.nv).map fun v => lam v * L.pat v i k).sum

/-! ### Quantities of a frame, by number

`0` is the constant `1`; then the four forces of each member (`fx`, `fy`, `ms`, `me`), the
three loads plus reactions of each node, and the factors of the load patterns. -/

/-- Number of a member force: `r = 0, 1, 2, 3` for `fx`, `fy`, `ms`, `me`. -/
def idMember (j : Fin m) (r : Nat) : Nat := 1 + 4 * j.val + r

/-- Number of the load plus reaction of node `i` in direction `k`. -/
def idNode (m : Nat) (i : Fin n) (k : Fin 3) : Nat := 1 + 4 * m + 3 * i.val + k.val

/-- Number of the factor of load pattern `v`. -/
def idLam (n m : Nat) (v : Nat) : Nat := 1 + 4 * m + 3 * n + v

/-- The value of quantity number `q` in the state `s` with the load factors `lam`. -/
def val {nv : Nat} (s : State n m) (lam : Fin nv → Rat) (q : Nat) : Rat :=
  if q = 0 then 1 else
  if h : q - 1 < 4 * m then
    let j : Fin m := ⟨(q - 1) / 4, by omega⟩
    match (q - 1) % 4 with
    | 0 => s.fx j
    | 1 => s.fy j
    | 2 => s.ms j
    | _ => s.me j
  else if h2 : q - 1 - 4 * m < 3 * n then
    s.p ⟨(q - 1 - 4 * m) / 3, by omega⟩ ⟨(q - 1 - 4 * m) % 3, by omega⟩
  else if h3 : q - 1 - 4 * m - 3 * n < nv then lam ⟨q - 1 - 4 * m - 3 * n, h3⟩
  else 0

/-- The value of a linear form `∑ c · quantity`. -/
def evalT {nv : Nat} (s : State n m) (lam : Fin nv → Rat) (T : List (Nat × Rat)) : Rat :=
  (T.map fun t => t.2 * val s lam t.1).sum

/-- A linear form times `w`. -/
def scaleT (w : Rat) (T : List (Nat × Rat)) : List (Nat × Rat) := T.map fun t => (t.1, w * t.2)

/-! ### Span loads and pinned members -/

/-- Loads spread along the members, and members pinned at both ends. Member `j` carries a
uniform load per unit length: `w j` across it (towards the left of the way from its start to its
end, the direction `(-dy, dx)` over the length) and `a j` along it (from its start to its end).
A pinned member has no moment at its ends (a brace, a strut, a tie). Over the length `L` of the
member the load adds up to `(-w dy + a dx, w dx + a dy)` (`loadX`, `loadY`), rational even when
`L` is not; its moment about the start is `w L² / 2`. -/
structure Spans (m : Nat) where
  /-- Load across the member, per unit length. -/
  w : Fin m → Rat
  /-- Load along the member, per unit length. -/
  a : Fin m → Rat
  /-- Pinned at both ends. -/
  pinned : Fin m → Bool

/-- No span loads and no pinned members. -/
def Spans.none (m : Nat) : Spans m := ⟨fun _ => 0, fun _ => 0, fun _ => false⟩

/-- The horizontal total of member `j`'s span load. -/
def loadX (sp : Spans m) (j : Fin m) : Rat := -sp.w j * F.dy j + sp.a j * F.dx j

/-- The vertical total of member `j`'s span load. -/
def loadY (sp : Spans m) (j : Fin m) : Rat := sp.w j * F.dx j + sp.a j * F.dy j

/-- Balance of the moments of member `j` about its start, as a form that is `0` in equilibrium:
`ms + me - dx fy + dy fx - w L² / 2`. -/
def memberEqT (sp : Spans m) (j : Fin m) : List (Nat × Rat) :=
  [(idMember j 2, 1), (idMember j 3, 1), (idMember j 1, -F.dx j), (idMember j 0, F.dy j),
    (0, -(sp.w j * F.lenSq j / 2))]

/-- What member `j` takes at node `i` in direction `k`, as a form: the force on the member at
that end (at its end, `-f` less its span load). -/
def takeT (sp : Spans m) (i : Fin n) (k : Fin 3) (j : Fin m) : List (Nat × Rat) :=
  match k with
  | 0 => (if F.start j = i then [(idMember j 0, 1)] else []) ++
      (if F.stop j = i then [(idMember j 0, -1), (0, -F.loadX sp j)] else [])
  | 1 => (if F.start j = i then [(idMember j 1, 1)] else []) ++
      (if F.stop j = i then [(idMember j 1, -1), (0, -F.loadY sp j)] else [])
  | 2 => (if F.start j = i then [(idMember j 2, 1)] else []) ++
      (if F.stop j = i then [(idMember j 3, 1)] else [])

/-- The forces at a section of member `j`, at the fraction `t` of its length from its start, as
forms (`r = 0, 1, 2`: those acting on the part of the member from the section to its end, at
the section, as `fx`, `fy`, `ms` act at the start; `r = 3`: the moment acting on the part from
the start to the section, at the section, as `me` acts at the end). From the balance of the part
from the start to the section: `fx + t · loadX`, `fy + t · loadY`,
`ms - t (dx fy - dy fx) - t² w L² / 2`, and its opposite. At `t = 0` they are `fx`, `fy`, `ms`
and `-ms`; at `t = 1` the last is `me` in equilibrium. -/
def atT (sp : Spans m) (j : Fin m) (r : Nat) (t : Rat) : List (Nat × Rat) :=
  let c := t * t * (sp.w j * F.lenSq j / 2)
  match r with
  | 0 => [(idMember j 0, 1), (0, t * F.loadX sp j)]
  | 1 => [(idMember j 1, 1), (0, t * F.loadY sp j)]
  | 2 => [(idMember j 2, 1), (idMember j 1, -(t * F.dx j)), (idMember j 0, t * F.dy j), (0, -c)]
  | _ => [(idMember j 2, -1), (idMember j 1, t * F.dx j), (idMember j 0, -(t * F.dy j)), (0, c)]

/-- The axial force of member `j` (tension positive) times `L / ℓ`, as a form:
`-(fx dx + fy dy) / ℓ`. With `ℓ` at least the length `L`, it lies between `0` and the axial
force, so a range of the axial force holds it too (`Frame.axial_scaled`): the form of a fuse
that is a member's axial force (a brace). -/
def axialT (j : Fin m) (ℓ : Rat) : List (Nat × Rat) :=
  [(idMember j 0, -(F.dx j / ℓ)), (idMember j 1, -(F.dy j / ℓ))]

/-- The members at each node, each listed once (`incArr_spec`). -/
def incArr : Array (List (Fin m)) :=
  (List.finRange m).foldl (fun A j =>
    let A := A.modify (F.start j) (j :: ·)
    if F.stop j = F.start j then A else A.modify (F.stop j) (j :: ·))
    (Array.replicate n [])

/-- Balance of node `i` in direction `k`, as a form that is `0` in equilibrium: what the
members `inc` (those at the node) take, minus the load plus reaction. -/
def nodeEqT (sp : Spans m) (inc : List (Fin m)) (i : Fin n) (k : Fin 3) :
    List (Nat × Rat) :=
  inc.flatMap (F.takeT sp i k) ++ [(idNode m i k, -1)]

/-- Where there is no support, the load plus reaction is the loading's, as a form that is `0`
for loaded states: `p - fixed - ∑ lam · pattern`. -/
def loadEqT (L : Loading n) (i : Fin n) (k : Fin 3) : List (Nat × Rat) :=
  [(idNode m i k, 1), (0, -L.fixed i k)] ++
    (List.finRange L.nv).map fun v => (idLam n m v.val, -L.pat v i k)

/-- Equal quantities next to each other added together. -/
def combine : List (Nat × Rat) → List (Nat × Rat)
  | [] => []
  | t :: T =>
    match combine T with
    | s :: R => if s.1 = t.1 then (t.1, t.2 + s.2) :: R else t :: s :: R
    | [] => [t]

/-- A free body: the multipliers of the equations that prove a demand. `members`: a multiplier
of the moment balance of some members; `nodes`: at some nodes, the multipliers of the three
balances (a virtual displacement and rotation); `pins`: multipliers of `ms = 0` and `me = 0` of
some pinned members. -/
structure FreeBody (n m : Nat) where
  /-- Multipliers of member balances. -/
  members : List (Fin m × Rat)
  /-- Multipliers of node balances, in the three directions. -/
  nodes : List (Fin n × Rat × Rat × Rat)
  /-- Multipliers of the end moments of pinned members (start, end). -/
  pins : List (Fin m × Rat × Rat) := []

/-- The multiplier of direction `k` of a node entry. -/
def FreeBody.weight (u : Rat × Rat × Rat) (k : Fin 3) : Rat :=
  match k with
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2

/-- The sum of the equations times their multipliers (each node balance with the loading's
loads where there is no support): a form that is `0` for every loaded state in equilibrium. -/
def comboT (L : Loading n) (sp : Spans m) (inc : Array (List (Fin m))) (B : FreeBody n m) :
    List (Nat × Rat) :=
  B.members.flatMap (fun t => scaleT t.2 (F.memberEqT sp t.1)) ++
    B.nodes.flatMap (fun e => (List.finRange 3).flatMap fun k =>
      scaleT (FreeBody.weight e.2 k)
        (F.nodeEqT sp (inc.getD e.1.val []) e.1 k ++
          (if L.restrained e.1 k then [] else loadEqT (m := m) L e.1 k))) ++
    B.pins.flatMap fun e =>
      if sp.pinned e.1 then [(idMember e.1 2, e.2.1), (idMember e.1 3, e.2.2)] else []

/-- **The identity check**: the form `demand - rhs - ∑ multiplier · equation` has every
coefficient `0` once sorted and combined, so `demand = rhs` in every loaded state in
equilibrium (`evalT_eq_of_identityB`). -/
def identityB (L : Loading n) (sp : Spans m) (inc : Array (List (Fin m))) (B : FreeBody n m)
    (demand rhs : List (Nat × Rat)) : Bool :=
  (combine ((demand ++ scaleT (-1) rhs ++ scaleT (-1) (F.comboT L sp inc B)).mergeSort
    (fun a b => a.1 ≤ b.1))).all fun t => t.2 == 0

/-- A protected part's demand in terms of the fuses, as a form: `other + ∑ factor · fuse`,
where fuse `k` is the form `fuseForm k` (a hinge moment, a load factor, or `axialT`). -/
def rhsT {f : Nat} (fuseForm : Fin f → List (Nat × Rat)) (P : Hierarchy.Part f) :
    List (Nat × Rat) :=
  (0, P.other) :: P.terms.flatMap fun t => scaleT t.2 (fuseForm t.1)

/-- **The frame capacity design check**: the hierarchy check of `D` (`Hierarchy.Design.okB`),
and for each protected part, a free body that proves its demand `demand` (a form in the frame's
quantities) equal to its expression in the fuses, in every loaded state in equilibrium. Linear
in the size of the frame and of the free bodies (sorting each free body's terms). -/
def capacityB (L : Loading n) (sp : Spans m) {f : Nat} (fuseForm : Fin f → List (Nat × Rat))
    (D : Hierarchy.Design f) (bodies : List (FreeBody n m × List (Nat × Rat))) : Bool :=
  let inc := F.incArr
  D.okB && bodies.length == D.parts.length &&
    (D.parts.zip bodies).all fun e => F.identityB L sp inc e.2.1 e.2.2 (rhsT fuseForm e.1)

end Frame

end Englib
