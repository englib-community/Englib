/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Structure.PolygonSection.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Cross-sections bounded by polygons: area, centroid and second moments, exactly

A cross-section is the inside of an outer polygon (a ring of corners) minus the insides of
holes. With corners `(y, z)` in exact numbers, its area, first moments and second moments are
sums over the edges of the moments of the triangles that each edge makes with one point (the
"fan"); holes, given clockwise, count negatively.

## Main definitions

* `PolygonSection.Pt`, `tri1`, `triY`, `triZ`, `triYY`, `triZZ`, `triYZ`: the area and the
  moments `∫ y`, `∫ z`, `∫ y²`, `∫ z²`, `∫ y z` of the triangle `p a b` (signed: positive when
  its corners turn anticlockwise), as polynomials of its corners.
* `PolygonSection.Moments`, `fanMoments`: the six moments of a ring of corners.
* `PolygonSection.Moments.centroidal`: the second moments about the centroid.
* `PolygonSection.Simple`, `Apart`, `Inside`: exact checks that a ring does not cross itself,
  that two rings do not touch, and that a corner is inside a ring.

## Main statements

* `PolygonSection.tri_cocycle`: the triangle moments add like signed areas: `[p a b] =
  [o a b] + [o b p] + [o p a]` (a polynomial identity, which also confirms the formulas).
* `PolygonSection.fanMoments_indep`: **the moments of a ring do not depend on the fan point**.
* `PolygonSection.fanMoments_translate`: moving a ring by `t` changes its moments by the
  parallel axis laws (`∫ (y + t)² = ∫ y² + 2 t ∫ y + t² A`, ...).
* `PolygonSection.Moments.centroidal_eq`: **the centroidal second moments are the second
  moments of the section moved so that its centroid is at the origin**.

## Implementation notes

That these sums are the integrals over the region is Green's theorem, and that a simple ring
bounds one region is the Jordan curve theorem: both are standard mathematics, not proved here.
What is proved is that the numbers are exactly these sums, that they do not depend on where the
fan is drawn from, and that they obey the parallel axis laws; the checks `Simple`, `Apart` and
`Inside` are exact.

## Tags

cross-section, polygon, area, centroid, second moment of area, product of inertia, holes

## Summary

- Contents: cross-sections bounded by polygons, with holes: area, centroid, second moments as exact
  sums over the edges; exact checks that rings are simple, apart and nested
- Results: triangle moments add like signed areas; **the moments do not depend on the fan point**;
  **parallel axis laws**; centroidal moments are those of the centred section
-/

@[expose] public section

open Finset

namespace Englib

namespace PolygonSection

instance : AddCommMonoid Moments where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul := nsmulRec

namespace Moments

variable (m n : Moments)

/-- `A` of a sum. -/
@[simp] theorem add_A : (m + n).A = m.A + n.A := rfl
/-- `Y` of a sum. -/
@[simp] theorem add_Y : (m + n).Y = m.Y + n.Y := rfl
/-- `Z` of a sum. -/
@[simp] theorem add_Z : (m + n).Z = m.Z + n.Z := rfl
/-- `YY` of a sum. -/
@[simp] theorem add_YY : (m + n).YY = m.YY + n.YY := rfl
/-- `ZZ` of a sum. -/
@[simp] theorem add_ZZ : (m + n).ZZ = m.ZZ + n.ZZ := rfl
/-- `YZ` of a sum. -/
@[simp] theorem add_YZ : (m + n).YZ = m.YZ + n.YZ := rfl
/-- `A` of zero. -/
@[simp] theorem zero_A : (0 : Moments).A = 0 := rfl
/-- `Y` of zero. -/
@[simp] theorem zero_Y : (0 : Moments).Y = 0 := rfl
/-- `Z` of zero. -/
@[simp] theorem zero_Z : (0 : Moments).Z = 0 := rfl
/-- `YY` of zero. -/
@[simp] theorem zero_YY : (0 : Moments).YY = 0 := rfl
/-- `ZZ` of zero. -/
@[simp] theorem zero_ZZ : (0 : Moments).ZZ = 0 := rfl
/-- `YZ` of zero. -/
@[simp] theorem zero_YZ : (0 : Moments).YZ = 0 := rfl

end Moments

/-- The moments of a ring of corners `v`, from the fan point `p`: the sum over its edges
`v i → v (i + 1)` (the last edge closes the ring). -/
def fanMoments {n : ℕ} (p : Pt) (v : Fin n → Pt) : Moments :=
  ∑ i, triMoments p (v i) (v (finRotate n i))

/-- The moments of a ring (from the origin). -/
def ringMoments {n : ℕ} (v : Fin n → Pt) : Moments := fanMoments (0, 0) v

/-- The checker's `nextQ` (in `Defs`, written by hand) is `finRotate n`. -/
theorem nextQ_eq {n : ℕ} (i : Fin n) : nextQ i = finRotate n i := by
  have := i.neZero
  rw [finRotate_apply]
  ext
  simp [nextQ, Fin.val_add]

/-- The checker's `fanMomentsQ` (over `ℚ`, in `Defs`, written by hand) is `fanMoments`. -/
theorem fanMomentsQ_eq {n : ℕ} (p : Pt) (v : Fin n → Pt) : fanMomentsQ p v = fanMoments p v := by
  simp only [fanMomentsQ, fanMoments, nextQ_eq, Fin.sum_ofFn]

/-- The checker's `ringMomentsQ` (over `ℚ`, in `Defs`, written by hand) is `ringMoments`. -/
theorem ringMomentsQ_eq {n : ℕ} (v : Fin n → Pt) : ringMomentsQ v = ringMoments v := by
  simp only [ringMomentsQ, ringMoments, fanMomentsQ_eq]

/-- **Triangle moments add like signed areas**: `[p a b] = [o a b] + [o b p] + [o p a]`. -/
theorem tri_cocycle (o p a b : Pt) :
    triMoments p a b = triMoments o a b + triMoments o b p + triMoments o p a := by
  ext <;>
  · simp only [triMoments, tri1, triY, triZ, triYY, triZZ, triYZ, Moments.add_A, Moments.add_Y,
      Moments.add_Z, Moments.add_YY, Moments.add_ZZ, Moments.add_YZ]
    ring

/-- Swapping two corners of a triangle changes the sign of its moments. -/
theorem tri_swap (o a b : Pt) : triMoments o a b + triMoments o b a = 0 := by
  ext <;>
  · simp only [triMoments, tri1, triY, triZ, triYY, triZZ, triYZ, Moments.add_A, Moments.add_Y,
      Moments.add_Z, Moments.add_YY, Moments.add_ZZ, Moments.add_YZ, Moments.zero_A,
      Moments.zero_Y, Moments.zero_Z, Moments.zero_YY, Moments.zero_ZZ, Moments.zero_YZ]
    ring

/-- **The moments of a ring do not depend on the fan point.** -/
theorem fanMoments_indep {n : ℕ} (o p : Pt) (v : Fin n → Pt) :
    fanMoments p v = fanMoments o v := by
  unfold fanMoments
  simp only [tri_cocycle o p]
  rw [sum_add_distrib, sum_add_distrib]
  have hrot : ∑ i, triMoments o (v (finRotate n i)) p = ∑ i, triMoments o (v i) p :=
    Equiv.sum_comp (finRotate n) (fun i => triMoments o (v i) p)
  have hz : ∑ i, triMoments o (v i) p + ∑ i, triMoments o p (v i) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => tri_swap o (v i) p
  rw [hrot, add_assoc, hz, add_zero]

/-- `Moments.shift` as an additive map. -/
def shiftHom (t : Pt) : Moments →+ Moments where
  toFun m := m.shift t
  map_zero' := by ext <;> simp [Moments.shift]
  map_add' a b := by ext <;> simp only [Moments.shift, Moments.add_A, Moments.add_Y,
    Moments.add_Z, Moments.add_YY, Moments.add_ZZ, Moments.add_YZ] <;> ring

/-- The moments of a triangle moved by `t`. -/
theorem triMoments_shift (p a b t : Pt) :
    triMoments (p.1 + t.1, p.2 + t.2) (a.1 + t.1, a.2 + t.2) (b.1 + t.1, b.2 + t.2) =
      (triMoments p a b).shift t := by
  ext <;>
  · simp only [triMoments, Moments.shift, tri1, triY, triZ, triYY, triZZ, triYZ]
    ring

/-- **Moving a ring by `t` changes its moments by the parallel axis laws.** -/
theorem fanMoments_translate {n : ℕ} (v : Fin n → Pt) (t : Pt) :
    ringMoments (shift v t) = (ringMoments v).shift t := by
  unfold ringMoments
  rw [← fanMoments_indep (0, 0) t (shift v t)]
  have : fanMoments t (shift v t) = shiftHom t (fanMoments (0, 0) v) := by
    unfold fanMoments
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have := triMoments_shift (0, 0) (v i) (v (finRotate n i)) t
    simp only [zero_add] at this
    exact this
  exact this

/-- **The centroidal second moments are those of the region moved so that its centroid is at
the origin.** -/
theorem Moments.centroidal_eq (m : Moments) (hA : m.A ≠ 0) :
    m.shift (-(m.Y / m.A), -(m.Z / m.A)) = m.centroidal := by
  ext <;> simp only [Moments.shift, Moments.centroidal] <;> field_simp <;> ring

/-! ## Exact checks of the geometry -/

/-- The next corner of a ring. -/
abbrev next {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- A simple ring: at least three corners, no edge of zero length, two edges that do not
follow each other have no point in common, and no edge turns straight back along the previous
one. -/
def Simple {n : ℕ} (v : Fin n → Pt) : Prop :=
  3 ≤ n ∧ (∀ i, v i ≠ v (next i)) ∧
    (∀ i j, i ≠ j → j ≠ next i → i ≠ next j → ¬ SegMeet (v i) (v (next i)) (v j) (v (next j))) ∧
    ∀ i, ¬ (orient (v i) (v (next i)) (v (next (next i))) = 0 ∧
      ((v (next i)).1 - (v i).1) * ((v (next (next i))).1 - (v (next i)).1) +
        ((v (next i)).2 - (v i).2) * ((v (next (next i))).2 - (v (next i)).2) < 0)

instance {n : ℕ} (v : Fin n → Pt) : Decidable (Simple v) := by unfold Simple; infer_instance

/-- Two rings have no point in common. -/
def Apart {n k : ℕ} (v : Fin n → Pt) (w : Fin k → Pt) : Prop :=
  ∀ i j, ¬ SegMeet (v i) (v (next i)) (w j) (w (next j))

instance {n k : ℕ} (v : Fin n → Pt) (w : Fin k → Pt) : Decidable (Apart v w) := by
  unfold Apart; infer_instance

/-- How many edges of the ring cross the ray from `q` towards `+y`. -/
def crossings {n : ℕ} (q : Pt) (v : Fin n → Pt) : ℕ :=
  (univ.filter fun i => Crosses q (v i) (v (next i))).card

/-- The checker's `crossingsQ` (in `Defs`, written by hand) is `crossings`. -/
theorem crossingsQ_eq {n : ℕ} (q : Pt) (v : Fin n → Pt) : crossingsQ q v = crossings q v := by
  simp only [crossingsQ, crossings, Finset.card_filter, Fin.sum_ofFn, nextQ_eq]

/-- `q` is inside the ring (an odd number of crossings; `q` not on the ring). -/
def Inside {n : ℕ} (q : Pt) (v : Fin n → Pt) : Prop := crossings q v % 2 = 1

instance {n : ℕ} (q : Pt) (v : Fin n → Pt) : Decidable (Inside q v) := by
  unfold Inside; infer_instance

/-- The checker's `SimpleQ` (in `Defs`, written by hand) is `Simple`. -/
theorem SimpleQ_eq {n : ℕ} (v : Fin n → Pt) : SimpleQ v = Simple v := by
  simp only [SimpleQ, Simple, nextQ_eq]

/-- The checker's `ApartQ` (in `Defs`, written by hand) is `Apart`. -/
theorem ApartQ_eq {n k : ℕ} (v : Fin n → Pt) (w : Fin k → Pt) : ApartQ v w = Apart v w := by
  simp only [ApartQ, Apart, nextQ_eq]

/-- The checker's `InsideQ` (in `Defs`, written by hand) is `Inside`. -/
theorem InsideQ_eq {n : ℕ} (q : Pt) (v : Fin n → Pt) : InsideQ q v = Inside q v := by
  simp only [InsideQ, Inside, crossingsQ_eq]

end PolygonSection

end Englib
