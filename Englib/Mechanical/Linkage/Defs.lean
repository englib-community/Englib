/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Planar linkages driven by a crank: definitions

The definitions of `Englib.Mechanical.Linkage` that the checker runs (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Linkage

variable {n : Nat}

/-! ### The mechanism -/

/-- A coordinate of a point of the mechanism: `a + b cos θ + d sin θ + Σ eᵢ xᵢ`, with `θ` the angle
of the crank and `x` the coordinates of the moving joints. -/
structure Form (n : Nat) where
  /-- Constant part. -/
  a : Rat
  /-- Factor of `cos θ`. -/
  b : Rat
  /-- Factor of `sin θ`. -/
  d : Rat
  /-- Factors of the coordinates of the joints. -/
  e : Fin n → Rat

/-- `f + c g`. -/
def Form.addMul (f : Form n) (c : Rat) (g : Form n) : Form n :=
  ⟨f.a + c * g.a, f.b + c * g.b, f.d + c * g.d, fun i => f.e i + c * g.e i⟩

/-- A quantity of the mechanism. -/
inductive Measure (n : Nat) where
  /-- One coordinate, or a sum of coordinates with factors. -/
  | lin (f : Form n)
  /-- The scalar product `X₁ X₂ + Y₁ Y₂` of two vectors. -/
  | dot (X₁ Y₁ X₂ Y₂ : Form n)

/-- The equations of the mechanism: each quantity has the given value at every moment (the square of
the length of a link; 0 for a point on a line). -/
structure System (n : Nat) where
  /-- The quantities. -/
  m : Fin n → Measure n
  /-- Their values. -/
  v : Fin n → Rat
  /-- The true value of a real mechanism may differ from `v` by this: tolerances of its lengths. -/
  tol : Fin n → Rat := fun _ => 0

/-- A limit on a quantity: from `lo` to `hi`, each of them if given. -/
structure Limit (n : Nat) where
  /-- The quantity. -/
  m : Measure n
  /-- Lowest value allowed. -/
  lo : Option Rat
  /-- Highest value allowed. -/
  hi : Option Rat

/-! ### Polynomials in one variable -/

/-- A polynomial, the constant first. -/
abbrev Poly1 := List Rat

/-- Sum. -/
def addP : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

/-- Product with a number. -/
def smulP (c : Rat) (p : Poly1) : Poly1 := if c = 0 then [] else p.map (c * ·)

/-- Product. -/
def mulP : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => addP (smulP a q) (0 :: mulP p q)

/-- Sum of `f 0, …, f (n − 1)`. -/
def sumP (f : Fin n → Poly1) : Poly1 := (List.finRange n).foldr (fun j acc => addP (f j) acc) []

/-- Sum of numbers. -/
def sumQ (f : Fin n → Rat) : Rat := ((List.finRange n).map f).sum

/-- A number at or above `|p(δ)|` wherever `|δ| ≤ h`. -/
def bnd (h : Rat) : Poly1 → Rat
  | [] => 0
  | a :: p => a.abs + h * bnd h p

/-- The value at `δ`. -/
def evalQ (δ : Rat) : Poly1 → Rat
  | [] => 0
  | a :: p => a + δ * evalQ δ p

/-- `p(δ) ≤ L` wherever `|δ| ≤ h`: a cubic is at most the largest of its four control values
(Bézier); the higher terms are bounded by their sizes. -/
def below (h : Rat) (p : Poly1) (L : Rat) : Bool :=
  let a := p.getD 0 0
  let b := p.getD 1 0 * h
  let c := p.getD 2 0 * (h * h)
  let d := p.getD 3 0 * (h * h * h)
  let r := L - h * h * h * h * bnd h (p.drop 4)
  decide (a + c - (b + d) ≤ r) && decide (a - c / 3 + (-b / 3 + d) ≤ r) &&
    decide (a - c / 3 + (b / 3 - d) ≤ r) && decide (a + c + (b + d) ≤ r)

/-! ### One piece of the turn -/

/-- One piece of the turn, not trusted. In a half-turn, `t = tan (θ / 2)` runs from −1 to 1 (`θ`
counted from the middle of the half-turn); the piece is `|t − t₀| ≤ h`. All polynomials are in
`t − t₀`. -/
structure Piece (n : Nat) where
  /-- The half-turn whose middle is at 180° (else at 0°). -/
  odd : Bool
  /-- Middle of the piece. -/
  t₀ : Rat
  /-- Half its width. -/
  h : Rat
  /-- Near `1 / (1 + t²)`. -/
  u : Poly1
  /-- Near the positions of the joints. -/
  x : Fin n → Poly1
  /-- Near the inverse of the slopes of the equations. -/
  Y : Fin n → Fin n → Rat
  /-- Sizes in which the errors of the positions are measured. -/
  w : Fin n → Rat
  /-- The joints are followed in a tube of this size. -/
  R : Rat

namespace Piece

variable (p : Piece n)

/-- `1` or `−1`: the sign of the direction of the crank in this half-turn. -/
def sgn : Rat := if p.odd then -1 else 1

/-- Near `cos θ`. -/
def cosP : Poly1 := smulP p.sgn (addP [-1] (smulP 2 p.u))

/-- Near `sin θ`. -/
def sinP : Poly1 := smulP (2 * p.sgn) (mulP [p.t₀, 1] p.u)

/-- The error of `cosP` and of `sinP`. -/
def turnError : Rat :=
  2 * bnd p.h (addP [1] (smulP (-1) (mulP (addP [1] (mulP [p.t₀, 1] [p.t₀, 1])) p.u)))

/-- Near a coordinate of a point. -/
def form (f : Form n) : Poly1 :=
  addP (addP [f.a] (addP (smulP f.b p.cosP) (smulP f.d p.sinP))) (sumP fun i => smulP (f.e i) (p.x
  i))

/-- The error of `form`, for joints in the tube of size `r`. -/
def formError (r : Rat) (f : Form n) : Rat :=
  (f.b.abs + f.d.abs) * p.turnError + r * sumQ fun i => (f.e i).abs * p.w i

/-- Near a quantity. -/
def meas : Measure n → Poly1
  | .lin f => p.form f
  | .dot X₁ Y₁ X₂ Y₂ => addP (mulP (p.form X₁) (p.form X₂)) (mulP (p.form Y₁) (p.form Y₂))

/-- The error of a product of two coordinates. -/
def prodError (r : Rat) (f g : Form n) : Rat :=
  bnd p.h (p.form f) * p.formError r g + p.formError r f * bnd p.h (p.form g) +
    p.formError r f * p.formError r g

/-- The error of `meas`. -/
def measError (r : Rat) : Measure n → Rat
  | .lin f => p.formError r f
  | .dot X₁ Y₁ X₂ Y₂ => p.prodError r X₁ X₂ + p.prodError r Y₁ Y₂

/-- Near the slope of a quantity in the coordinate `j` of the joints. -/
def grad (j : Fin n) : Measure n → Poly1
  | .lin f => [f.e j]
  | .dot X₁ Y₁ X₂ Y₂ =>
    addP (addP (smulP (X₁.e j) (p.form X₂)) (smulP (X₂.e j) (p.form X₁)))
      (addP (smulP (Y₁.e j) (p.form Y₂)) (smulP (Y₂.e j) (p.form Y₁)))

/-- The error of `grad`. -/
def gradError (r : Rat) (j : Fin n) : Measure n → Rat
  | .lin _ => 0
  | .dot X₁ Y₁ X₂ Y₂ =>
    (X₁.e j).abs * p.formError r X₂ + (X₂.e j).abs * p.formError r X₁ +
      ((Y₁.e j).abs * p.formError r Y₂ + (Y₂.e j).abs * p.formError r Y₁)

/-- The largest of `f 0, …, f (n − 1)`, and 0. -/
def maxOver (f : Fin n → Rat) : Rat := (List.finRange n).foldr (fun i a => max (f i) a) 0

/-- The factor by which one correction brings two points of the tube closer. -/
def factor (S : System n) : Rat :=
  let G : Vector (Vector Poly1 n) n := Vector.ofFn fun k => Vector.ofFn fun j => p.grad j (S.m k)
  let E : Vector (Vector Rat n) n :=
    Vector.ofFn fun k => Vector.ofFn fun j => p.gradError p.R j (S.m k)
  maxOver fun i => (sumQ fun j =>
    (bnd p.h (addP [if i = j then 1 else 0] (sumP fun k => smulP (-p.Y i k) G[k][j])) +
      sumQ fun k => (p.Y i k).abs * E[k][j]) * p.w j) / p.w i

/-- The size of the correction in the middle of the tube, for every value within the tolerances. -/
def start (S : System n) : Rat :=
  let V : Vector Poly1 n := Vector.ofFn fun k => addP (p.meas (S.m k)) [-S.v k]
  let E : Vector Rat n := Vector.ofFn fun k => p.measError 0 (S.m k) + (S.tol k).abs
  maxOver fun i => (bnd p.h (sumP fun k => smulP (p.Y i k) V[k]) +
    sumQ fun k => (p.Y i k).abs * E[k]) / p.w i

/-- The size of the tube that holds the solution. -/
def tight (S : System n) : Rat := p.start S / (1 - p.factor S)

/-- The tube holds exactly one position of the joints for every angle of the piece. -/
def tubeOk (S : System n) : Bool :=
  decide (0 ≤ p.h) && decide (-1 ≤ p.t₀ - p.h) && decide (p.t₀ + p.h ≤ 1) &&
    (List.finRange n).all (fun i => decide (0 < p.w i)) && decide (0 < p.R) &&
    decide (p.factor S < 1) && decide (p.start S < (1 - p.factor S) * p.R)

/-- The joints move from the middle of the tube by `Y (v − S.v)`, for the values `v` of a real
mechanism, up to this size: corrections of second order. -/
def remainder (S : System n) (r : Rat) : Rat :=
  p.factor S * r + p.start { S with tol := fun _ => 0 }

/-- The error of `meas`, with the effect of each tolerance added up over the joints first: they move
together. `r` is the size of the tube and `r'` the `remainder`. -/
def driftError (S : System n) (r r' : Rat) (m : Measure n) : Rat :=
  let G : Vector Poly1 n := Vector.ofFn fun j => p.grad j m
  p.measError 0 m +
    (sumQ fun k => bnd p.h (sumP fun j => smulP (p.Y j k) G[j]) * (S.tol k).abs) +
    sumQ fun j => (bnd p.h G[j] * r' + p.gradError (r / 2) j m * r) * p.w j

/-- The mechanism has no tolerance. -/
def _root_.Englib.Linkage.System.exact (S : System n) : Bool :=
  (List.finRange n).all fun k => decide (S.tol k = 0)

/-- The error of `meas` for the joints of a piece: the smaller of two bounds. -/
def limitError (S : System n) (r r' : Rat) (m : Measure n) : Rat :=
  let e := p.measError r m
  if S.exact then e else min e (p.driftError S r r' m)

/-- A limit holds in the whole piece, when `e` is the error of `meas`. -/
def limitOk (e : Rat) (l : Limit n) : Bool :=
  let v := p.meas l.m
  (match l.hi with
    | some hi => below p.h v (hi - e)
    | none => true) &&
  (match l.lo with
    | some lo => below p.h (smulP (-1) v) (-lo - e)
    | none => true)

/-- The check of one piece. -/
def ok (S : System n) (Ls : List (Limit n)) : Bool :=
  p.tubeOk S &&
    let r := p.tight S
    let r' := if S.exact then 0 else p.remainder S r
    Ls.all fun l => p.limitOk (p.limitError S r r' l.m) l

/-- The piece `q` starts at the angle where `p` ends, `0` being the first angle of a half-turn: with
the same half-turn, or with the next one. -/
def meets (p q : Piece n) : Bool :=
  if p.odd = q.odd then decide (q.t₀ - q.h = p.t₀ + p.h)
  else decide (p.t₀ + p.h = 1) && decide (q.t₀ - q.h = -1)

/-- The position at the end of `p` is the one followed by `q`: it lies in the tube of `q`. -/
def joins (S : System n) (p q : Piece n) : Bool :=
  p.meets q && (List.finRange n).all fun i =>
    decide ((evalQ p.h (p.x i) - evalQ (-q.h) (q.x i)).abs + p.tight S * p.w i ≤ q.R * q.w i)

end Piece

/-- A chain of pieces: each passes, and each continues the one before. -/
def chainOk (S : System n) (Ls : List (Limit n)) : Piece n → List (Piece n) → Bool
  | p, [] => p.ok S Ls
  | p, q :: qs => p.ok S Ls && p.joins S q && chainOk S Ls q qs

/-- The last piece of a chain. -/
def lastOf : Piece n → List (Piece n) → Piece n
  | p, [] => p
  | _, q :: qs => lastOf q qs

/-- The number of half-turns begun after the first piece. -/
def halves : Piece n → List (Piece n) → Nat
  | _, [] => 0
  | p, q :: qs => (if p.odd = q.odd then 0 else 1) + halves q qs

end Linkage

end Englib
