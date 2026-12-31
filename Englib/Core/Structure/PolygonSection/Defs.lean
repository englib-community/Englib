/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Cross-sections bounded by polygons: area, centroid and second moments, exactly: definitions

The definitions of `Englib.Core.Structure.PolygonSection` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace PolygonSection

/-- A point of the section's plane: `(y, z)`. -/
abbrev Pt := Rat × Rat

/-- Signed area of the triangle `p a b` (positive when `p, a, b` turn anticlockwise). -/
def tri1 (p a b : Pt) : Rat := ((a.1 - p.1) * (b.2 - p.2) - (b.1 - p.1) * (a.2 - p.2)) / 2

/-- `∫ y` over the triangle `p a b` (signed). -/
def triY (p a b : Pt) : Rat := tri1 p a b * (p.1 + a.1 + b.1) / 3

/-- `∫ z` over the triangle `p a b` (signed). -/
def triZ (p a b : Pt) : Rat := tri1 p a b * (p.2 + a.2 + b.2) / 3

/-- `∫ y²` over the triangle `p a b` (signed). -/
def triYY (p a b : Pt) : Rat :=
  tri1 p a b * (p.1 ^ 2 + a.1 ^ 2 + b.1 ^ 2 + p.1 * a.1 + p.1 * b.1 + a.1 * b.1) / 6

/-- `∫ z²` over the triangle `p a b` (signed). -/
def triZZ (p a b : Pt) : Rat :=
  tri1 p a b * (p.2 ^ 2 + a.2 ^ 2 + b.2 ^ 2 + p.2 * a.2 + p.2 * b.2 + a.2 * b.2) / 6

/-- `∫ y z` over the triangle `p a b` (signed). -/
def triYZ (p a b : Pt) : Rat :=
  tri1 p a b * (2 * p.1 * p.2 + 2 * a.1 * a.2 + 2 * b.1 * b.2 + p.1 * a.2 + a.1 * p.2 +
    p.1 * b.2 + b.1 * p.2 + a.1 * b.2 + b.1 * a.2) / 12

/-- The six moments of a region: area `A`, `∫ y`, `∫ z`, `∫ y²`, `∫ z²`, `∫ y z`. -/
@[ext]
structure Moments where
  /-- Area. -/
  A : Rat
  /-- First moment `∫ y`. -/
  Y : Rat
  /-- First moment `∫ z`. -/
  Z : Rat
  /-- Second moment `∫ y²`. -/
  YY : Rat
  /-- Second moment `∫ z²`. -/
  ZZ : Rat
  /-- Product moment `∫ y z`. -/
  YZ : Rat
  deriving DecidableEq

/-- The six moments of the triangle `p a b`. -/
def triMoments (p a b : Pt) : Moments :=
  ⟨tri1 p a b, triY p a b, triZ p a b, triYY p a b, triZZ p a b, triYZ p a b⟩

instance : Add Moments := ⟨fun m n => ⟨m.A + n.A, m.Y + n.Y, m.Z + n.Z, m.YY + n.YY,
  m.ZZ + n.ZZ, m.YZ + n.YZ⟩⟩

instance : Zero Moments := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- A ring moved by `t`. -/
def shift {n : Nat} (v : Fin n → Pt) (t : Pt) : Fin n → Pt :=
  fun i => ((v i).1 + t.1, (v i).2 + t.2)

/-- How the moments change when the region moves by `t` (parallel axis laws). -/
def Moments.shift (m : Moments) (t : Pt) : Moments :=
  ⟨m.A, m.Y + t.1 * m.A, m.Z + t.2 * m.A, m.YY + 2 * t.1 * m.Y + t.1 ^ 2 * m.A,
    m.ZZ + 2 * t.2 * m.Z + t.2 ^ 2 * m.A, m.YZ + t.2 * m.Y + t.1 * m.Z + t.1 * t.2 * m.A⟩

/-- The second moments about the centroid (`A ≠ 0`): `∫ (y − c_y)²`, `∫ (z − c_z)²`,
`∫ (y − c_y)(z − c_z)`, with the centroid `c = (∫ y / A, ∫ z / A)`. -/
def Moments.centroidal (m : Moments) : Moments :=
  ⟨m.A, 0, 0, m.YY - m.Y ^ 2 / m.A, m.ZZ - m.Z ^ 2 / m.A, m.YZ - m.Y * m.Z / m.A⟩

/-- Twice the signed area of the triangle `a b c` (positive when it turns anticlockwise). -/
def orient (a b c : Pt) : Rat := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `c` lies in the box spanned by `a` and `b` (on the segment `a b` when the three are
aligned). -/
def Between (a b c : Pt) : Prop :=
  min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1 ∧ min a.2 b.2 ≤ c.2 ∧ c.2 ≤ max a.2 b.2

instance (a b c : Pt) : Decidable (Between a b c) := by unfold Between; infer_instance

/-- The closed segments `a b` and `c d` have a point in common. -/
def SegMeet (a b c d : Pt) : Prop :=
  ((0 < orient a b c ∧ orient a b d < 0 ∨ orient a b c < 0 ∧ 0 < orient a b d) ∧
      (0 < orient c d a ∧ orient c d b < 0 ∨ orient c d a < 0 ∧ 0 < orient c d b)) ∨
    (orient a b c = 0 ∧ Between a b c) ∨ (orient a b d = 0 ∧ Between a b d) ∨
    (orient c d a = 0 ∧ Between c d a) ∨ (orient c d b = 0 ∧ Between c d b)

instance (a b c d : Pt) : Decidable (SegMeet a b c d) := by unfold SegMeet; infer_instance

/-- The edge `a b` crosses the ray from `q` towards `+y` (half-open rule at the corners). -/
def Crosses (q a b : Pt) : Prop :=
  (q.2 < a.2 ↔ ¬ q.2 < b.2) ∧ q.1 < a.1 + (q.2 - a.2) * (b.1 - a.1) / (b.2 - a.2)

instance (q a b : Pt) : Decidable (Crosses q a b) := by unfold Crosses; infer_instance

/-- The next corner of a ring, `i + 1` (the last one goes back to the first). Mathlib's
`finRotate n i`, the model's `next` (`nextQ_eq`); written by hand. -/
def nextQ {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The moments of a ring of corners `v` from the fan point `p`. Over `Rat`, the model's
`fanMoments` (`fanMomentsQ_eq`); written by hand. -/
def fanMomentsQ {n : Nat} (p : Pt) (v : Fin n → Pt) : Moments :=
  (List.ofFn fun i => triMoments p (v i) (v (nextQ i))).sum

/-- The moments of a ring (from the origin). Over `Rat`, the model's `ringMoments`
(`ringMomentsQ_eq`); written by hand. -/
def ringMomentsQ {n : Nat} (v : Fin n → Pt) : Moments := fanMomentsQ (0, 0) v

/-- How many edges of the ring cross the ray from `q` towards `+y`. The model's `crossings`
(`crossingsQ_eq`); written by hand. -/
def crossingsQ {n : Nat} (q : Pt) (v : Fin n → Pt) : Nat :=
  (List.ofFn fun i => if Crosses q (v i) (v (nextQ i)) then 1 else 0).sum

/-- A simple ring. The model's `Simple` (`SimpleQ_eq`); written by hand. -/
def SimpleQ {n : Nat} (v : Fin n → Pt) : Prop :=
  3 ≤ n ∧ (∀ i, v i ≠ v (nextQ i)) ∧
    (∀ i j, i ≠ j → j ≠ nextQ i → i ≠ nextQ j →
      ¬ SegMeet (v i) (v (nextQ i)) (v j) (v (nextQ j))) ∧
    ∀ i, ¬ (orient (v i) (v (nextQ i)) (v (nextQ (nextQ i))) = 0 ∧
      ((v (nextQ i)).1 - (v i).1) * ((v (nextQ (nextQ i))).1 - (v (nextQ i)).1) +
        ((v (nextQ i)).2 - (v i).2) * ((v (nextQ (nextQ i))).2 - (v (nextQ i)).2) < 0)

instance {n : Nat} (v : Fin n → Pt) : Decidable (SimpleQ v) := by unfold SimpleQ; infer_instance

/-- Two rings have no point in common. The model's `Apart` (`ApartQ_eq`); written by hand. -/
def ApartQ {n k : Nat} (v : Fin n → Pt) (w : Fin k → Pt) : Prop :=
  ∀ i j, ¬ SegMeet (v i) (v (nextQ i)) (w j) (w (nextQ j))

instance {n k : Nat} (v : Fin n → Pt) (w : Fin k → Pt) : Decidable (ApartQ v w) := by
  unfold ApartQ; infer_instance

/-- `q` is inside the ring. The model's `Inside` (`InsideQ_eq`); written by hand. -/
def InsideQ {n : Nat} (q : Pt) (v : Fin n → Pt) : Prop := crossingsQ q v % 2 = 1

instance {n : Nat} (q : Pt) (v : Fin n → Pt) : Decidable (InsideQ q v) := by
  unfold InsideQ; infer_instance

end PolygonSection

end Englib

