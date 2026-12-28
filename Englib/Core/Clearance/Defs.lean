/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Clearance of moves from triangles: definitions

What the checker runs; the theorems are in `Englib.Core.Clearance`. Whole numbers: the caller
chooses a unit so small that every coordinate is a whole number of it.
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

/-- A rectangle with sides along the axes. -/
structure Box where
  /-- Lowest abscissa. -/
  x0 : Int
  /-- Lowest ordinate. -/
  y0 : Int
  /-- Highest abscissa. -/
  x1 : Int
  /-- Highest ordinate. -/
  y1 : Int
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

/-- Triangles in a tree. A node holds a box; it is of use when the box holds the triangles below. -/
inductive Tree where
  /-- Nothing. -/
  | empty
  /-- One triangle. -/
  | leaf (t : Tri)
  /-- Two trees in a box. -/
  | node (b : Box) (l r : Tree)
  deriving Inhabited

/-- The triangles of a tree. -/
def Tree.tris : Tree → List Tri
  | .empty => []
  | .leaf t => [t]
  | .node _ l r => l.tris ++ r.tris

/-- The box holds the point. -/
def Box.holds (b : Box) (p : Pt) : Bool := b.x0 ≤ p.x && p.x ≤ b.x1 && b.y0 ≤ p.y && p.y ≤ b.y1

/-- The box holds the triangle. -/
def Box.holdsTri (b : Box) (t : Tri) : Bool := b.holds t.a && b.holds t.b && b.holds t.c

/-- The first box lies in the second. -/
def Box.inside (b c : Box) : Bool := c.x0 ≤ b.x0 && b.x1 ≤ c.x1 && c.y0 ≤ b.y0 && b.y1 ≤ c.y1

/-- Every triangle of the tree lies in the box `b`, and every node holds what is below it. -/
def Tree.within (b : Box) : Tree → Bool
  | .empty => true
  | .leaf t => b.holdsTri t
  | .node c l r => c.inside b && l.within c && r.within c

/-- Every node holds what is below it. -/
def Tree.ok : Tree → Bool
  | .empty => true
  | .leaf _ => true
  | .node c l r => l.within c && r.within c

/-- The box is at least `r` from the segment `p q` along an axis. -/
@[inline] def Box.far (b : Box) (p q : Pt) (r : Int) : Bool :=
  max p.x q.x + r ≤ b.x0 || b.x1 + r ≤ min p.x q.x || max p.y q.y + r ≤ b.y0 ||
    b.y1 + r ≤ min p.y q.y

/-- The segment `p q` is at least `r` from every triangle of the tree. -/
def Tree.clear (p q : Pt) (r : Int) : Tree → Bool
  | .empty => true
  | .leaf t => Clearance.clear p q r t
  | .node b l u => b.far p q r || l.clear p q r && u.clear p q r

end Englib.Core.Clearance
