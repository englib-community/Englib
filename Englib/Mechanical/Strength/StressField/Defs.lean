/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Parallel.Defs

/-!
# Stress fields and strength criteria: the tests over the integers

The definitions of `Englib.Mechanical.Strength.StressField` that the checker runs, without
Mathlib. A point's stresses, the factors of the load cases and the limits are multiplied by common
denominators first, so that every test is on integers; no square root is taken. What each test
means is proved in the model.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section
universe u v

namespace Englib

namespace StressField

/-- A state of stress at a point: the six components of the symmetric stress tensor, normal
stresses positive in tension. Shear stresses are stresses (`τ`), so there is no factor 2. -/
structure Stress (α : Type u) where
  /-- Normal stress along `x`. -/
  xx : α
  /-- Normal stress along `y`. -/
  yy : α
  /-- Normal stress along `z`. -/
  zz : α
  /-- Shear stress in the plane `xy`. -/
  xy : α
  /-- Shear stress in the plane `yz`. -/
  yz : α
  /-- Shear stress in the plane `xz`. -/
  xz : α

namespace Stress

/-- The same function applied to each component. -/
def map {α : Type u} {β : Type v} (f : α → β) (s : Stress α) : Stress β :=
  ⟨f s.xx, f s.yy, f s.zz, f s.xy, f s.yz, f s.xz⟩

/-- The stress `s + a d`: the load case `d` added with the factor `a`. -/
def addMul {α : Type u} [Add α] [Mul α] (s : Stress α) (a : α) (d : Stress α) : Stress α :=
  ⟨s.xx + a * d.xx, s.yy + a * d.yy, s.zz + a * d.zz,
    s.xy + a * d.xy, s.yz + a * d.yz, s.xz + a * d.xz⟩

/-- No stress. -/
def zero {α : Type u} [OfNat α 0] : Stress α := ⟨0, 0, 0, 0, 0, 0⟩

/-- The square of the von Mises stress. -/
def misesSqZ (s : Stress Int) : Int :=
  s.xx * s.xx + s.yy * s.yy + s.zz * s.zz - s.xx * s.yy - s.yy * s.zz - s.zz * s.xx +
    3 * (s.xy * s.xy + s.yz * s.yz + s.xz * s.xz)

/-- The determinant of the stress tensor. -/
def detZ (s : Stress Int) : Int :=
  s.xx * (s.yy * s.zz - s.yz * s.yz) - s.xy * (s.xy * s.zz - s.yz * s.xz) +
    s.xz * (s.xy * s.yz - s.yy * s.xz)

/-- `3 s − (trace of s) I`: three times the deviatoric stress. -/
def dev3Z (s : Stress Int) : Stress Int :=
  let t := s.xx + s.yy + s.zz
  ⟨3 * s.xx - t, 3 * s.yy - t, 3 * s.zz - t, 3 * s.xy, 3 * s.yz, 3 * s.xz⟩

/-- Whether every normal stress of `s`, on every plane, is at most `b`: the coefficients of the
characteristic polynomial of `b I − s` are not negative. -/
def normalLeZ (s : Stress Int) (b : Int) : Bool :=
  let x := b - s.xx
  let y := b - s.yy
  let z := b - s.zz
  decide (0 ≤ x + y + z) &&
  decide (0 ≤ x * y + y * z + z * x - (s.xy * s.xy + s.yz * s.yz + s.xz * s.xz)) &&
  decide (0 ≤ detZ ⟨x, y, z, -s.xy, -s.yz, -s.xz⟩)

end Stress

/-- A strength criterion with its limits. At a multiplier `m` of the limits (`1`: the limits as
they are):

* `mises l`: the von Mises stress is at most `m l`;
* `tresca l`: twice the greatest shear stress is at most `m l`;
* `principal t c`: the greatest principal stress is at most `m t`, the least at least `− m c`
  (each limit only if given);
* `druckerPrager p q l`: `p I₁ + q √J₂ ≤ m l`, with `I₁` the sum of the normal stresses (positive
  in tension) and `J₂` a third of the square of the von Mises stress. -/
inductive Crit (α : Type u) where
  /-- Von Mises. -/
  | mises (l : α)
  /-- Tresca. -/
  | tresca (l : α)
  /-- Greatest and least principal stress. -/
  | principal (t c : Option α)
  /-- Drucker–Prager. -/
  | druckerPrager (p q l : α)

namespace Crit

/-- The same criterion with the function `f` applied to its numbers. -/
def map {α : Type u} {β : Type v} (f : α → β) : Crit α → Crit β
  | mises l => mises (f l)
  | tresca l => tresca (f l)
  | principal t c => principal (t.map f) (c.map f)
  | druckerPrager p q l => druckerPrager (f p) (f q) (f l)

/-- Whether the numbers of a criterion have a meaning: limits above 0, at least one of them, and
for Drucker–Prager `p ≥ 0` and `q > 0`. -/
def Valid : Crit Rat → Prop
  | mises l => 0 < l
  | tresca l => 0 < l
  | principal t c => (t ≠ none ∨ c ≠ none) ∧ (∀ x ∈ t, 0 < x) ∧ ∀ x ∈ c, 0 < x
  | druckerPrager p q l => 0 ≤ p ∧ 0 < q ∧ 0 < l

instance (c : Crit Rat) : Decidable c.Valid := by
  cases c <;> unfold Valid <;> infer_instance

/-- The denominator taken out of the limits of a criterion. -/
def den : Crit Rat → Nat
  | mises l => l.den
  | tresca l => l.den
  | principal t c => (t.map (·.den)).getD 1 * (c.map (·.den)).getD 1
  | druckerPrager _ _ l => l.den

/-- The criterion with integers, for stresses multiplied by `den`. -/
def toZ : Crit Rat → Crit Int
  | mises l => mises l.num
  | tresca l => tresca l.num
  | principal t c =>
    principal (t.map fun x => x.num * ((c.map (·.den)).getD 1 : Nat))
      (c.map fun x => x.num * ((t.map (·.den)).getD 1 : Nat))
  | druckerPrager p q l =>
    druckerPrager (p.num * q.den) (q.num * p.den) (l.num * (p.den * q.den : Nat))

/-- **The test of one state of stress**, at the multiplier `a` of the limits. -/
def ok (c : Crit Int) (a : Int) (s : Stress Int) : Bool :=
  match c with
  | mises l =>
    let b := a * l
    decide (0 ≤ b) && decide (s.misesSqZ ≤ b * b)
  | tresca l =>
    let b := a * l
    let A := b * b
    let Q := s.misesSqZ
    decide (0 ≤ b) && decide (Q ≤ A) && (decide (4 * Q ≤ 3 * A) ||
      let W := s.dev3Z.detZ
      let r := 3 * A - Q
      decide (0 ≤ (3 * A - 4 * Q) * (r * r) + W * W))
  | principal t c =>
    (match t with
      | none => true
      | some l => s.normalLeZ (a * l)) &&
    (match c with
      | none => true
      | some l => (s.map (- ·)).normalLeZ (a * l))
  | druckerPrager p q l =>
    let r := a * l - p * (s.xx + s.yy + s.zz)
    decide (0 ≤ r) && decide (q * q * s.misesSqZ ≤ 3 * (r * r))

end Crit

/-- A load case at one point: its stress, and the least and greatest value of its factor. -/
abbrev Dir (α : Type u) := Stress α × α × α

/-- The greatest value of a linear form `g` of the stress over every combination. -/
def hiOf (g : Stress Int → Int) : Int → List (Dir Int) → Int
  | acc, [] => acc
  | acc, (d, lo, hi) :: t => let v := g d; hiOf g (acc + max (lo * v) (hi * v)) t

/-- The least value of a linear form `g` of the stress over every combination. -/
def loOf (g : Stress Int → Int) : Int → List (Dir Int) → Int
  | acc, [] => acc
  | acc, (d, lo, hi) :: t => let v := g d; loOf g (acc + min (lo * v) (hi * v)) t

/-- A bound of the absolute value of a linear form over every combination. -/
def magOf (g : Stress Int → Int) (s : Stress Int) (l : List (Dir Int)) : Int :=
  max (hiOf g (g s) l) (-loOf g (g s) l)

/-- The square of `magOf`. -/
def sqOf (g : Stress Int → Int) (s : Stress Int) (l : List (Dir Int)) : Int :=
  let m := magOf g s l
  m * m

/-- A bound of twice the square of the von Mises stress over every combination: each of the six
differences and shear stresses at its greatest. -/
def twoMisesHi (s : Stress Int) (l : List (Dir Int)) : Int :=
  sqOf (fun s => s.xx - s.yy) s l + sqOf (fun s => s.yy - s.zz) s l +
    sqOf (fun s => s.zz - s.xx) s l +
    6 * (sqOf Stress.xy s l + sqOf Stress.yz s l + sqOf Stress.xz s l)

/-- A quick test that is enough for every combination (and not necessary): interval bounds of the
linear forms of the stress. -/
def quick (c : Crit Int) (a : Int) (s : Stress Int) (l : List (Dir Int)) : Bool :=
  match c with
  | .mises m =>
    let b := a * m
    decide (0 ≤ b) && decide (twoMisesHi s l ≤ 2 * (b * b))
  | .tresca m =>
    let b := a * m
    decide (0 ≤ b) && decide (2 * twoMisesHi s l ≤ 3 * (b * b))
  | .principal t c =>
    let p := magOf Stress.xy s l
    let q := magOf Stress.yz s l
    let r := magOf Stress.xz s l
    (match t with
      | none => true
      | some m =>
        let b := a * m
        decide (hiOf Stress.xx s.xx l + p + r ≤ b) && decide (hiOf Stress.yy s.yy l + p + q ≤ b) &&
          decide (hiOf Stress.zz s.zz l + q + r ≤ b)) &&
    (match c with
      | none => true
      | some m =>
        let b := a * m
        decide (p + r - loOf Stress.xx s.xx l ≤ b) && decide (p + q - loOf Stress.yy s.yy l ≤ b) &&
          decide (q + r - loOf Stress.zz s.zz l ≤ b))
  | .druckerPrager p q m =>
    let g : Stress Int → Int := fun s => p * (s.xx + s.yy + s.zz)
    let r := a * m - hiOf g (g s) l
    decide (0 ≤ r) && decide (q * q * twoMisesHi s l ≤ 6 * (r * r))

/-- **The test of every combination at one point**: `s` plus each load case times any factor in its
range. The quick test first; if it does not say yes, the first factor at each end of its range
(enough, because the states that a criterion admits form a convex set). -/
def boxOk (c : Crit Int) (a : Int) : Stress Int → List (Dir Int) → Bool
  | s, [] => c.ok a s
  | s, (d, lo, hi) :: t =>
    (!t.isEmpty && quick c a s ((d, lo, hi) :: t)) ||
      (boxOk c a (s.addMul lo d) t && (lo == hi || boxOk c a (s.addMul hi d) t))

/-- A number of the table: numerator and denominator. -/
abbrev Entry := Int × Nat

/-- A load case: its stress at each point, and the range of its factor. -/
structure Case where
  /-- The stress at each point. -/
  at_ : Nat → Stress Entry
  /-- Least factor. -/
  lo : Rat
  /-- Greatest factor. -/
  hi : Rat

/-- How finely the use of the limits is computed: in millionths of the limits. A choice of this
library. -/
def steps : Nat := 1000000

/-- The product of the denominators of the factors. -/
def factorDen : List Case → Nat
  | [] => 1
  | c :: t => c.lo.den * c.hi.den * factorDen t

/-- The least common multiple of the denominators of a stress. -/
def stressDen (s : Stress Entry) : Nat :=
  let l := fun a b : Nat => if a == b then a else Nat.lcm a b
  l (l (l s.xx.2 s.yy.2) (l s.zz.2 s.xy.2)) (l s.yz.2 s.xz.2)

/-- The numerator of an entry over the denominator `D`. -/
def over (D : Nat) (e : Entry) : Int := if e.2 == D then e.1 else e.1 * ((D / e.2 : Nat) : Int)

/-- The common denominator of the stresses of some load cases at a point. -/
def pointDen (l : List (Stress Entry × Int × Int)) : Nat :=
  match l with
  | [] => 1
  | [s] => stressDen s.1
  | s :: t => Nat.lcm (stressDen s.1) (pointDen t)

/-- A load case with integer factors, for the point loop: the factors multiplied by the
denominators of the factors and of the limits, and by `steps`. -/
structure CaseZ where
  /-- The stress at each point. -/
  at_ : Nat → Stress Entry
  /-- Least factor. -/
  lo : Int
  /-- Greatest factor. -/
  hi : Int

/-- `CaseZ` of a load case, with `F` the product of the denominators of the factors and `E` that
of the limits. -/
def Case.toZ (F E : Nat) (c : Case) : CaseZ :=
  ⟨c.at_, c.lo.num * ((F / c.lo.den * E * steps : Nat) : Int),
    c.hi.num * ((F / c.hi.den * E * steps : Nat) : Int)⟩

/-- What the test needs at a point: the common denominator, and the load cases in integers. -/
def dirs (cs : List CaseZ) (p : Nat) : Nat × List (Dir Int) :=
  let l := cs.map fun c => (c.at_ p, c.lo, c.hi)
  let D := pointDen l
  (D, l.map fun x => (x.1.map (over D), x.2))

/-- The test of a point from its `dirs`, at `k` steps of the limits. -/
def dirsOk (c : Crit Int) (F : Nat) (x : Nat × List (Dir Int)) (k : Nat) : Bool :=
  decide (0 < x.1) && boxOk c ((k * F * x.1 : Nat) : Int) Stress.zero x.2

/-- Search of the smallest `k` above `lo` with `t k`, for a test that stays true once true: `hi` is
a value at which it is true, `n` the number of halvings left. -/
def halve (t : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | n + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let m := (lo + hi) / 2
      if t m then halve t n lo m else halve t n m hi

/-- Doubling from `hi` until `t` holds, then `halve`; `0` if `n` doublings are not enough. -/
def climb (t : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, lo, hi =>
    if t hi then halve t (hi.log2 + 1) lo hi else climb t n hi (2 * hi)

/-- The most doublings of `climb`. The largest ratio of two binary64 numbers is below
`2 ^ 2100`. -/
def maxDoublings : Nat := 2200

/-- The points of a list, one after the other: `k` steps are enough for those already seen, `w` is
the point that needed them. `f p` is what the test needs at the point `p` (computed once), `g` the
test. `none` when the search fails (a zero denominator). -/
def peakFrom {β : Type} (f : Nat → β) (g : β → Nat → Bool) :
    List Nat → Nat → Nat → Option (Nat × Nat)
  | [], k, w => some (k, w)
  | p :: ps, k, w =>
    let x := f p
    if g x k then peakFrom f g ps k w
    else
      let r := climb (g x) maxDoublings k (2 * k + 1)
      if k < r && g x r then peakFrom f g ps r p else none

/-- The larger of two results. -/
def larger : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some a, some b => some (if a.1 < b.1 then b else a)
  | _, _ => none

/-- How many points each task handles (any value gives the same bound). -/
def pointsPerTask : Nat := 4096

/-- **The peak of the use of the limits** over the points `0, …, n − 1`: a number `k` of steps that
is enough at every point, and the point that needs it. -/
def peak {β : Type} (f : Nat → β) (g : β → Nat → Bool) (n : Nat) : Option (Nat × Nat) :=
  (Par.map 1 (fun j => peakFrom f g (List.range' (j * pointsPerTask)
    (min pointsPerTask (n - j * pointsPerTask))) 0 (j * pointsPerTask))
    (List.range (n / pointsPerTask + 1))).foldl larger (some (0, 0))

/-- The data of a stress field: a criterion and load cases on `points` points. -/
structure Field where
  /-- The criterion with its limits. -/
  crit : Crit Rat
  /-- The number of points. -/
  points : Nat
  /-- The load cases. -/
  cases : List Case

namespace Field

/-- Whether the data have a meaning: a valid criterion, at least one point and one load case, and
ranges of factors that are not empty. -/
def Valid (S : Field) : Prop :=
  S.crit.Valid ∧ 0 < S.points ∧ S.cases ≠ [] ∧ ∀ c ∈ S.cases, c.lo ≤ c.hi

instance (S : Field) : Decidable S.Valid := by unfold Valid; infer_instance

/-- The test of a point: `test S p k` says whether every combination is within `k` steps of the
limits. -/
def test (S : Field) (p k : Nat) : Bool :=
  let F := factorDen S.cases
  dirsOk S.crit.toZ F (dirs (S.cases.map (Case.toZ F S.crit.den)) p) k

/-- The peak of the use of the limits, and its point. -/
def peak (S : Field) : Option (Nat × Nat) :=
  let F := factorDen S.cases
  let Z := S.cases.map (Case.toZ F S.crit.den)
  let c := S.crit.toZ
  StressField.peak (dirs Z) (dirsOk c F) S.points

end Field

end StressField

end Englib
