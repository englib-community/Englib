/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Clearance of moves from prisms: definitions

What the checker runs; the theorems are in `Englib.Core.Clearance`. Whole numbers: the caller
chooses a unit so small that every coordinate is a whole number of it.

A prism is a triangle of the plane between two heights. Prisms stand in a tree of boxes, so a
move is compared with its neighbours only.
-/

@[expose] public section

namespace Englib.Core.Clearance

/-- A point of the plane. -/
structure Pt where
  /-- Abscissa. -/
  x : Int
  /-- Ordinate. -/
  y : Int
  deriving Inhabited, DecidableEq

/-- A triangle, with its inside. -/
structure Tri where
  /-- First corner. -/
  a : Pt
  /-- Second corner. -/
  b : Pt
  /-- Third corner. -/
  c : Pt
  deriving Inhabited, DecidableEq

/-- A triangle of the plane between two heights. -/
structure Prism where
  /-- The triangle. -/
  t : Tri
  /-- The lowest height. -/
  lo : Int
  /-- The highest height. -/
  hi : Int
  deriving Inhabited, DecidableEq

/-- A box with sides along the axes. -/
structure Box where
  /-- Lowest abscissa. -/
  x0 : Int
  /-- Lowest ordinate. -/
  y0 : Int
  /-- Highest abscissa. -/
  x1 : Int
  /-- Highest ordinate. -/
  y1 : Int
  /-- Lowest height. -/
  z0 : Int
  /-- Highest height. -/
  z1 : Int
  deriving Inhabited, DecidableEq

/-- `nx x + ny y`. -/
@[inline] def dot (nx ny : Int) (p : Pt) : Int := nx * p.x + ny * p.y

/-- Along the direction `(nx, ny)`, every point of the segment `p q` lies at least `r` beyond every
point of the triangle. -/
@[inline] def apart (p q : Pt) (r : Int) (t : Tri) (nx ny : Int) : Bool :=
  let g := min (dot nx ny p) (dot nx ny q) -
    max (dot nx ny t.a) (max (dot nx ny t.b) (dot nx ny t.c))
  0 < g && r * r * (nx * nx + ny * ny) ≤ g * g

/-- The segment `p q` is at least `r` from the triangle. The directions tried are those in which two
convex shapes of the plane can be nearest: across a side of the triangle, across the segment, and
from a corner to an end. -/
def clear (p q : Pt) (r : Int) (t : Tri) : Bool :=
  let side := fun (u v : Pt) => apart p q r t (v.y - u.y) (u.x - v.x) ||
    apart p q r t (u.y - v.y) (v.x - u.x)
  let ends := fun (u w : Pt) => apart p q r t (u.x - w.x) (u.y - w.y)
  side t.a t.b || side t.b t.c || side t.c t.a || side p q || ends p t.a || ends p t.b ||
    ends p t.c || ends q t.a || ends q t.b || ends q t.c

/-- Prisms in a tree. A node holds a box; it is of use when the box holds the prisms below. -/
inductive Tree where
  /-- Nothing. -/
  | empty
  /-- One prism. -/
  | leaf (p : Prism)
  /-- Two trees in a box. -/
  | node (b : Box) (l r : Tree)
  deriving Inhabited

/-- The prisms of a tree, in order. -/
def Tree.prisms : Tree → List Prism
  | .empty => []
  | .leaf p => [p]
  | .node _ l r => l.prisms ++ r.prisms

/-- The box holds the point. -/
def Box.holds (b : Box) (p : Pt) : Bool := b.x0 ≤ p.x && p.x ≤ b.x1 && b.y0 ≤ p.y && p.y ≤ b.y1

/-- The box holds the prism. -/
def Box.holdsPrism (b : Box) (s : Prism) : Bool :=
  b.holds s.t.a && b.holds s.t.b && b.holds s.t.c && b.z0 ≤ s.lo && s.hi ≤ b.z1

/-- The first box lies in the second. -/
def Box.inside (b c : Box) : Bool :=
  c.x0 ≤ b.x0 && b.x1 ≤ c.x1 && c.y0 ≤ b.y0 && b.y1 ≤ c.y1 && c.z0 ≤ b.z0 && b.z1 ≤ c.z1

/-- Every prism of the tree lies in the box `b`, and every node holds what is below it. -/
def Tree.within (b : Box) : Tree → Bool
  | .empty => true
  | .leaf s => b.holdsPrism s
  | .node c l r => c.inside b && l.within c && r.within c

/-- Every node holds what is below it. -/
def Tree.ok : Tree → Bool
  | .empty => true
  | .leaf _ => true
  | .node c l r => l.within c && r.within c

/-- The box is at least `r` from the segment `p q` along an axis of the plane. -/
@[inline] def Box.far (b : Box) (p q : Pt) (r : Int) : Bool :=
  max p.x q.x + r ≤ b.x0 || b.x1 + r ≤ min p.x q.x || max p.y q.y + r ≤ b.y0 ||
    b.y1 + r ≤ min p.y q.y

/-- The segment `p q` is at least `r` from every prism of the tree whose heights meet `z0 .. z1`.
A prism that is wholly above or below does not count. -/
def Tree.clear (p q : Pt) (r z0 z1 : Int) : Tree → Bool
  | .empty => true
  | .leaf s => z1 < s.lo || s.hi < z0 || Clearance.clear p q r s.t
  | .node b l u => z1 < b.z0 || b.z1 < z0 || b.far p q r || l.clear p q r z0 z1 &&
    u.clear p q r z0 z1

/-- The smallest box of the plane that holds a triangle (the heights are not used). -/
def Tri.box (t : Tri) : Box :=
  ⟨min t.a.x (min t.b.x t.c.x), min t.a.y (min t.b.y t.c.y),
    max t.a.x (max t.b.x t.c.x), max t.a.y (max t.b.y t.c.y), 0, 0⟩

/-- The smallest box that holds a prism. -/
def Prism.box (s : Prism) : Box := { s.t.box with z0 := s.lo, z1 := s.hi }

/-- Two boxes are at least `r` apart along an axis of the plane. -/
@[inline] def Box.apart (a c : Box) (r : Int) : Bool :=
  a.x1 + r ≤ c.x0 || c.x1 + r ≤ a.x0 || a.y1 + r ≤ c.y0 || c.y1 + r ≤ a.y0

/-- The box `a` of the plane is at least `r` from every prism of the tree whose heights meet
`z0 .. z1`, by their boxes: a test that never says yes wrongly, and may say no to a prism that is
near only by its box. -/
def Tree.clearBox (a : Box) (r z0 z1 : Int) : Tree → Bool
  | .empty => true
  | .leaf s => z1 < s.lo || s.hi < z0 || a.apart s.box r
  | .node b l u => z1 < b.z0 || b.z1 < z0 || a.apart b r || l.clearBox a r z0 z1 &&
    u.clearBox a r z0 z1

/-- The smallest box that holds two boxes. -/
def Box.join (a b : Box) : Box :=
  ⟨min a.x0 b.x0, min a.y0 b.y0, max a.x1 b.x1, max a.y1 b.y1, min a.z0 b.z0, max a.z1 b.z1⟩

/-- The box at the top of a tree (an empty box for an empty tree). -/
def Tree.box : Tree → Box
  | .empty => ⟨0, 0, 0, 0, 0, 0⟩
  | .leaf s => s.box
  | .node b _ _ => b

/-- A tree of the prisms, cut in two halves of the list, again and again, **in the order given**:
the prisms of the tree are the list. Nothing here is trusted: the checker proves that every box
holds what is below it (`Tree.ok`), and that the prisms of the tree are the list. How near the
prisms of a box are to each other, that is, how fast the tree is, depends on the order: the
producer of a certificate puts neighbours side by side. -/
def Tree.ofList : Nat → List Prism → Tree
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | _ + 1, [s] => .leaf s
  | n + 1, ps =>
    let l := Tree.ofList n (ps.take (ps.length / 2))
    let r := Tree.ofList n (ps.drop (ps.length / 2))
    .node (l.box.join r.box) l r

end Englib.Core.Clearance
