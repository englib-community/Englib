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
  deriving Inhabited, DecidableEq, Repr

/-- A triangle, with its inside. -/
structure Tri where
  /-- First corner. -/
  a : Pt
  /-- Second corner. -/
  b : Pt
  /-- Third corner. -/
  c : Pt
  deriving Inhabited, DecidableEq

/-- A triangle of the plane between two heights, which exists from a moment on: `born` counts the
moves of a program that came before it (0 for what is there from the start: a clamp, a vise). -/
structure Prism where
  /-- The triangle. -/
  t : Tri
  /-- The lowest height. -/
  lo : Int
  /-- The highest height. -/
  hi : Int
  /-- The moment from which it is there (see `Tree.clear`). -/
  born : Nat := 0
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
  /-- The earliest moment of birth of the prisms inside. -/
  b0 : Nat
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
  b.holds s.t.a && b.holds s.t.b && b.holds s.t.c && b.z0 ≤ s.lo && s.hi ≤ b.z1 && b.b0 ≤ s.born

/-- The first box lies in the second. -/
def Box.inside (b c : Box) : Bool :=
  c.x0 ≤ b.x0 && b.x1 ≤ c.x1 && c.y0 ≤ b.y0 && b.y1 ≤ c.y1 && c.z0 ≤ b.z0 && b.z1 ≤ c.z1 &&
    c.b0 ≤ b.b0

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

/-- The segment `p q` is at least `r` from every prism of the tree that is there at the moment `now`
(`born < now`) and whose heights overlap the open interval `z0 .. z1`. A prism that is wholly above
or below (touching included) does not count. -/
def Tree.clear (p q : Pt) (r z0 z1 : Int) (now : Nat) : Tree → Bool
  | .empty => true
  | .leaf s => now ≤ s.born || z1 ≤ s.lo || s.hi ≤ z0 || Clearance.clear p q r s.t
  | .node b l u => now ≤ b.b0 || z1 ≤ b.z0 || b.z1 ≤ z0 || b.far p q r ||
    l.clear p q r z0 z1 now && u.clear p q r z0 z1 now

/-- The smallest box of the plane that holds a triangle (the heights are not used). -/
def Tri.box (t : Tri) : Box :=
  ⟨min t.a.x (min t.b.x t.c.x), min t.a.y (min t.b.y t.c.y),
    max t.a.x (max t.b.x t.c.x), max t.a.y (max t.b.y t.c.y), 0, 0, 0⟩

/-- The smallest box that holds a prism. -/
def Prism.box (s : Prism) : Box := { s.t.box with z0 := s.lo, z1 := s.hi, b0 := s.born }

/-- Four points with a common denominator: `(x i / d, y i / d)` for `i = 0, 1, 2, 3`, and their
convex hull (`d > 0`). A segment, a box, a trapezoid: a shape that a tool takes during a move. The
points are in order around the shape (a segment repeats its end). -/
structure Quad where
  /-- The common denominator. -/
  d : Int
  /-- First point. -/
  x0 : Int
  /-- First point. -/
  y0 : Int
  /-- Second point. -/
  x1 : Int
  /-- Second point. -/
  y1 : Int
  /-- Third point. -/
  x2 : Int
  /-- Third point. -/
  y2 : Int
  /-- Fourth point. -/
  x3 : Int
  /-- Fourth point. -/
  y3 : Int
  deriving Inhabited, DecidableEq

/-- The smallest value of `nx x + ny y` over the four points, times `d`. -/
@[inline] def Quad.low (q : Quad) (nx ny : Int) : Int :=
  min (min (nx * q.x0 + ny * q.y0) (nx * q.x1 + ny * q.y1))
    (min (nx * q.x2 + ny * q.y2) (nx * q.x3 + ny * q.y3))

/-- Along the direction `(nx, ny)`, every point of the quad lies at least `r` beyond every point of
the triangle. -/
@[inline] def apartQ (q : Quad) (r : Int) (t : Tri) (nx ny : Int) : Bool :=
  let g := q.low nx ny - q.d * max (dot nx ny t.a) (max (dot nx ny t.b) (dot nx ny t.c))
  0 < g && r * r * (nx * nx + ny * ny) * (q.d * q.d) ≤ g * g

/-- The directions in which a quad and a triangle can be nearest: across a side of either, and
from a corner of one to a corner of the other. -/
def Quad.dirs (q : Quad) (t : Tri) : List (Int × Int) :=
  let edge := fun (u v : Pt) => [(v.y - u.y, u.x - v.x), (u.y - v.y, v.x - u.x)]
  let qe := fun (ax ay bx by_ : Int) => [(by_ - ay, ax - bx), (ay - by_, bx - ax)]
  let qc := [(q.x0, q.y0), (q.x1, q.y1), (q.x2, q.y2), (q.x3, q.y3)]
  let tc := [t.a, t.b, t.c]
  qe q.x0 q.y0 q.x1 q.y1 ++ qe q.x1 q.y1 q.x2 q.y2 ++ qe q.x2 q.y2 q.x3 q.y3 ++
    qe q.x3 q.y3 q.x0 q.y0 ++ edge t.a t.b ++ edge t.b t.c ++ edge t.c t.a ++
    qc.flatMap fun p => tc.map fun u => (p.1 - q.d * u.x, p.2 - q.d * u.y)

/-- The quad is at least `r` from the triangle. -/
def clearQ (q : Quad) (r : Int) (t : Tri) : Bool := (q.dirs t).any fun n => apartQ q r t n.1 n.2

/-- The box is at least `r` from the quad along an axis of the plane. -/
@[inline] def Box.apartQ (b : Box) (q : Quad) (r : Int) : Bool :=
  max (max q.x0 q.x1) (max q.x2 q.x3) + r * q.d ≤ b.x0 * q.d ||
  b.x1 * q.d + r * q.d ≤ min (min q.x0 q.x1) (min q.x2 q.x3) ||
  max (max q.y0 q.y1) (max q.y2 q.y3) + r * q.d ≤ b.y0 * q.d ||
  b.y1 * q.d + r * q.d ≤ min (min q.y0 q.y1) (min q.y2 q.y3)

/-- The quad is at least `r` from every prism of the tree that is there at the moment `now` and
whose heights overlap the open interval `z0 .. z1` (as `Tree.clear`). -/
def Tree.clearQ (q : Quad) (r z0 z1 : Int) (now : Nat) : Tree → Bool
  | .empty => true
  | .leaf s => now ≤ s.born || z1 ≤ s.lo || s.hi ≤ z0 || Clearance.clearQ q r s.t
  | .node b l u => now ≤ b.b0 || z1 ≤ b.z0 || b.z1 ≤ z0 || b.apartQ q r ||
    l.clearQ q r z0 z1 now && u.clearQ q r z0 z1 now

/-- The prisms of a tree that are there at the moment `now`, whose heights meet `z0 .. z1` and whose
boxes meet the box `x0 .. x1`, `y0 .. y1`. -/
def Tree.collect (x0 y0 x1 y1 z0 z1 : Int) (now : Nat) : Tree → List Prism
  | .empty => []
  | .leaf s => if now ≤ s.born || s.hi < z0 || z1 < s.lo then [] else [s]
  | .node b l u =>
    if now ≤ b.b0 || b.z1 < z0 || z1 < b.z0 || b.x1 < x0 || x1 < b.x0 || b.y1 < y0 || y1 < b.y0
    then [] else l.collect x0 y0 x1 y1 z0 z1 now ++ u.collect x0 y0 x1 y1 z0 z1 now

/-- The smallest box that holds two boxes. -/
def Box.join (a b : Box) : Box :=
  ⟨min a.x0 b.x0, min a.y0 b.y0, max a.x1 b.x1, max a.y1 b.y1, min a.z0 b.z0, max a.z1 b.z1,
    min a.b0 b.b0⟩

/-- The box at the top of a tree (an empty box for an empty tree). -/
def Tree.box : Tree → Box
  | .empty => ⟨0, 0, 0, 0, 0, 0, 0⟩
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
