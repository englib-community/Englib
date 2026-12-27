/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Interval.Defs
public import Englib.Core.MatQ.Defs

/-!
# Response over a whole band of frequencies: definitions

The definitions of `Englib.Mechanical.Vibration.Response` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Response

/-! ### The machine -/

variable {n : Nat}

/-- Mass, damping and stiffness matrices of a machine, or what one uncertain value adds to them. -/
structure Part (n : Nat) where
  /-- Mass. -/
  M : Fin n → Fin n → Rat
  /-- Damping. -/
  C : Fin n → Fin n → Rat
  /-- Stiffness. -/
  K : Fin n → Fin n → Rat

/-- `A + x B`, each entry computed once. -/
def Part.addMul (A : Part n) (x : Rat) (B : Part n) : Part n :=
  let M := MatQ.memo fun i j => A.M i j + x * B.M i j
  let C := MatQ.memo fun i j => A.C i j + x * B.C i j
  let K := MatQ.memo fun i j => A.K i j + x * B.K i j
  ⟨M, C, K⟩

/-- `A + x₁ B₁ + x₂ B₂ + …`. -/
def Part.combine (A : Part n) : List (Part n) → List Rat → Part n
  | B :: Bs, x :: xs => (A.addMul x B).combine Bs xs
  | _, _ => A

/-- A harmonic load. With the reference motion `s(t) = cos(ω t)`, the load on coordinate `i` is
`f₀ᵢ s + f₁ᵢ s' + f₂ᵢ s''`: `f₀` for a force of constant amplitude, `f₀` and `f₁` for a moving base
that acts through springs and dampers, `f₂` for a load that grows as `ω²` (an unbalance). -/
structure Load (n : Nat) where
  /-- Load per unit of `s`. -/
  f₀ : Fin n → Rat
  /-- Load per unit of `s'`. -/
  f₁ : Fin n → Rat
  /-- Load per unit of `s''`. -/
  f₂ : Fin n → Rat

/-- An output `Σᵢ (c₀ᵢ xᵢ + c₁ᵢ xᵢ' + c₂ᵢ xᵢ'')` and its limit: a displacement, a velocity, an
acceleration, or the force in a spring with a damper. -/
structure Output (n : Nat) where
  /-- Factors of the displacements. -/
  c₀ : Fin n → Rat
  /-- Factors of the velocities. -/
  c₁ : Fin n → Rat
  /-- Factors of the accelerations. -/
  c₂ : Fin n → Rat
  /-- The amplitude must not exceed this. -/
  limit : Rat

/-- A machine with uncertain values, its loads and the outputs to limit. The matrices are
`base + p₁ parts₁ + p₂ parts₂ + …`. -/
structure System (n : Nat) where
  /-- The matrices when every uncertain value is 0. -/
  base : Part n
  /-- What one unit of each uncertain value adds. -/
  parts : List (Part n)
  /-- The loads, each acting alone. -/
  loads : List (Load n)
  /-- The outputs. -/
  outs : List (Output n)

/-- A range of frequencies and a range for each uncertain value. -/
structure Box where
  /-- Circular frequencies (rad/s). -/
  om : Interval Rat
  /-- Uncertain values. -/
  ps : List (Interval Rat)

/-- The middle of a range. -/
def mid (I : Interval Rat) : Rat := (I.lo + I.hi) / 2

/-- Half the width of a range. -/
def rad (I : Interval Rat) : Rat := (I.hi - I.lo) / 2

/-! ### Complex numbers with whole parts, and polynomials of them

The check of a box uses whole numbers only: all the numbers of the machine are first multiplied by
common factors. Sums and products of whole numbers need no reduction of fractions, which makes the
check about ten times faster. -/

/-- A complex number `re + i im` with whole parts. -/
structure CZ where
  /-- Real part. -/
  re : Int
  /-- Imaginary part. -/
  im : Int

namespace CZ

/-- Zero. -/
def zero : CZ := ⟨0, 0⟩

/-- Sum. -/
def add (a b : CZ) : CZ := ⟨a.re + b.re, a.im + b.im⟩

/-- Opposite. -/
def neg (a : CZ) : CZ := ⟨-a.re, -a.im⟩

/-- Product. -/
def mul (a b : CZ) : CZ := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Product with a whole number. -/
def smul (c : Int) (a : CZ) : CZ := ⟨c * a.re, c * a.im⟩

/-- At or above twice the modulus: twice the larger part plus the smaller one, in absolute value
(at most 12 % above). -/
def mag2 (a : CZ) : Int :=
  2 * max (a.re.natAbs : Int) a.im.natAbs + min (a.re.natAbs : Int) a.im.natAbs

/-- The square of the modulus. -/
def nsq (a : CZ) : Int := a.re * a.re + a.im * a.im

end CZ

/-- A polynomial in one real variable `δ` with complex coefficients, the constant first. -/
abbrev CPoly := List CZ

/-- Sum of two polynomials. -/
def addP : CPoly → CPoly → CPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => a.add b :: addP p q

/-- Opposite of a polynomial. -/
def negP (p : CPoly) : CPoly := p.map CZ.neg

/-- Product of two polynomials. -/
def mulP : CPoly → CPoly → CPoly
  | [], _ => []
  | a :: p, q => addP (q.map a.mul) (CZ.zero :: mulP p q)

/-- Sum of the polynomials `f 0, …, f (n − 1)`. -/
def sumP {n : Nat} (f : Fin n → CPoly) : CPoly :=
  (List.finRange n).foldr (fun j acc => addP (f j) acc) []

/-- A number at or above twice the modulus of the polynomial wherever `|δ| ≤ h`. -/
def bnd2 (h : Int) : CPoly → Int
  | [] => 0
  | a :: p => a.mag2 + h * bnd2 h p

/-- `k + i ω c − ω² m` at `ω = ω₀ + δ`, as a polynomial in `δ`. -/
def quadPoly (ω₀ : Int) (k c m : CZ) : CPoly :=
  [⟨k.re - ω₀ * c.im - ω₀ * ω₀ * m.re, k.im + ω₀ * c.re - ω₀ * ω₀ * m.im⟩,
    ⟨-c.im - 2 * ω₀ * m.re, c.re - 2 * ω₀ * m.im⟩, ⟨-m.re, -m.im⟩]

/-- The same for real `k`, `c`, `m`; the empty polynomial when all three are 0. -/
def realPoly (ω₀ k c m : Int) : CPoly :=
  if k = 0 ∧ c = 0 ∧ m = 0 then [] else quadPoly ω₀ ⟨k, 0⟩ ⟨c, 0⟩ ⟨m, 0⟩

/-- The polynomial has modulus at most `L` wherever `|δ| ≤ h`. Its first four terms are a cubic
curve in the plane, which lies in the convex hull of its four control points (Bézier; here 3 times
as large, to stay whole); the other terms are bounded by their sizes. -/
def hullOk (h : Int) (p : CPoly) (L : Rat) : Bool :=
  let a := (p.getD 0 .zero).smul 3
  let b := (p.getD 1 .zero).smul h
  let c := (p.getD 2 .zero).smul (h * h)
  let d := (p.getD 3 .zero).smul (3 * (h * h * h))
  let r := 3 * L - 3 * ((h * h * h * h * bnd2 h (p.drop 4) : Int) : Rat) / 2
  let ok (z : CZ) : Bool := decide ((z.nsq : Rat) ≤ r * r)
  decide (0 ≤ r) &&
    ok ((a.add (c.smul 3)).add ((b.smul 3).add d).neg) &&
    ok ((a.add c.neg).add (b.neg.add d)) &&
    ok ((a.add c.neg).add (b.add d.neg)) &&
    ok ((a.add (c.smul 3)).add ((b.smul 3).add d))

/-! ### The machine in whole numbers -/

/-- A square table of whole numbers. -/
abbrev ZMat (n : Nat) := Vector (Vector Int n) n

/-- Mass, damping and stiffness matrices with whole entries. -/
structure ZPart (n : Nat) where
  /-- Mass. -/
  M : ZMat n
  /-- Damping. -/
  C : ZMat n
  /-- Stiffness. -/
  K : ZMat n

/-- The three vectors of a load or of an output, with whole entries. -/
structure ZTriple (n : Nat) where
  /-- With `s` or `x`. -/
  a₀ : Vector Int n
  /-- With `s'` or `x'`. -/
  a₁ : Vector Int n
  /-- With `s''` or `x''`. -/
  a₂ : Vector Int n

/-- A machine whose numbers were all multiplied by `L`. -/
structure ZSystem (n : Nat) where
  /-- The common factor. -/
  L : Int
  /-- The matrices when every uncertain value is 0. -/
  base : ZPart n
  /-- What one unit of each uncertain value adds. -/
  parts : List (ZPart n)
  /-- The loads. -/
  loads : List (ZTriple n)
  /-- The outputs. -/
  outs : List (ZTriple n)

/-- `Z = L A`, entry by entry. -/
def ZMat.ok (L : Int) (Z : ZMat n) (A : Fin n → Fin n → Rat) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide ((Z[i][j] : Rat) = L * A i j)

/-- `Z = L A`, matrix by matrix. -/
def ZPart.ok (L : Int) (Z : ZPart n) (A : Part n) : Bool :=
  Z.M.ok L A.M && Z.C.ok L A.C && Z.K.ok L A.K

/-- `z = L v`, entry by entry. -/
def vecOk (L : Int) (z : Vector Int n) (v : Fin n → Rat) : Bool :=
  (List.finRange n).all fun i => decide ((z[i] : Rat) = L * v i)

/-- `f` holds for the pairs of two lists of the same length. -/
def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allPairs f as bs
  | _, _ => false

/-- The whole numbers of `Z` are those of `S`, times `L > 0`. -/
def ZSystem.ok (Z : ZSystem n) (S : System n) : Bool :=
  decide (0 < Z.L) && Z.base.ok Z.L S.base && allPairs (fun z A => z.ok Z.L A) Z.parts S.parts &&
    allPairs (fun z F => vecOk Z.L z.a₀ F.f₀ && vecOk Z.L z.a₁ F.f₁ && vecOk Z.L z.a₂ F.f₂)
      Z.loads S.loads &&
    allPairs (fun z o => vecOk Z.L z.a₀ o.c₀ && vecOk Z.L z.a₁ o.c₁ && vecOk Z.L z.a₂ o.c₂)
      Z.outs S.outs

/-- A table from its entries. -/
def zmat (f : Fin n → Fin n → Int) : ZMat n := Vector.ofFn fun i => Vector.ofFn (f i)

/-- `c A + x B`. -/
def ZPart.lin (c : Int) (A : ZPart n) (x : Int) (B : ZPart n) : ZPart n :=
  ⟨zmat fun i j => c * A.M[i][j] + x * B.M[i][j], zmat fun i j => c * A.C[i][j] + x * B.C[i][j],
    zmat fun i j => c * A.K[i][j] + x * B.K[i][j]⟩

/-- `A + t₁ B₁ + t₂ B₂ + …`. -/
def ZPart.combine (A : ZPart n) : List (ZPart n) → List Int → ZPart n
  | B :: Bs, t :: ts => (ZPart.lin 1 A t B).combine Bs ts
  | _, _ => A

/-- The matrices `ν μ² K`, `ν μ C`, `ν M`: those of the machine when the frequency is counted in
units of `1 / μ`, times `ν μ²`. -/
def ZPart.scale (ν μ : Int) (A : ZPart n) : ZPart n :=
  ⟨zmat fun i j => ν * A.M[i][j], zmat fun i j => ν * μ * A.C[i][j],
    zmat fun i j => ν * (μ * μ) * A.K[i][j]⟩

/-- The same change of units for a load or an output. -/
def ZTriple.scale (ν μ : Int) (F : ZTriple n) : ZTriple n :=
  ⟨Vector.ofFn fun i => ν * (μ * μ) * F.a₀[i], Vector.ofFn fun i => ν * μ * F.a₁[i],
    Vector.ofFn fun i => ν * F.a₂[i]⟩

/-! ### The check of one box -/

/-- What the search gives for a box, not trusted. All of it is in whole numbers, in units chosen by
the search: the frequency in units of `1 / μ`, the uncertain values in units of `1 / ν`, the
approximate inverse in units of `1 / σ`, the response in units of `1 / τ`. -/
structure Leaf (n : Nat) where
  /-- Units of the frequency. -/
  μ : Int
  /-- Units of the uncertain values. -/
  ν : Int
  /-- Units of the approximate inverse. -/
  σ : Int
  /-- Units of the response. -/
  τ : Int
  /-- Middle of the frequencies. -/
  W : Int
  /-- Half their width. -/
  H : Int
  /-- Middles of the uncertain values. -/
  T : List Int
  /-- Half their widths. -/
  R : List Int
  /-- Near the inverse of `K + i ω C − ω² M` in the middle of the box: real part. -/
  P : ZMat n
  /-- Its imaginary part. -/
  Q : ZMat n
  /-- Sizes in which the errors of the coordinates are measured. -/
  w : Vector Int n
  /-- For each load, the approximate response, as a polynomial in the frequency. -/
  sols : List (Vector CPoly n)

/-- The entries of each column that are not 0, with their rows. -/
def columns (B : ZMat n) : Vector (List (Fin n × Int)) n :=
  Vector.ofFn fun j => (List.finRange n).filterMap fun k =>
    if B[k][j] = 0 then none else some (k, B[k][j])

/-- Entry `j` of a row times a matrix given by its columns. -/
def rowTimes (a : Vector Int n) (B : List (Fin n × Int)) : Int :=
  (B.map fun e => a[e.1] * e.2).sum

/-- The products of `P + i Q` with the three matrices of a part. -/
structure Prod (n : Nat) where
  /-- With the mass. -/
  M : Vector (Vector CZ n) n
  /-- With the damping. -/
  C : Vector (Vector CZ n) n
  /-- With the stiffness. -/
  K : Vector (Vector CZ n) n

/-- The product of `P + i Q` with a real matrix. -/
def prodMat (P Q A : ZMat n) : Vector (Vector CZ n) n :=
  let c := columns A
  Vector.ofFn fun i => let p := P[i]; let q := Q[i]
    Vector.ofFn fun j => ⟨rowTimes p c[j], rowTimes q c[j]⟩

/-- The products of `P + i Q` with the matrices of a part. -/
def prod (P Q : ZMat n) (A : ZPart n) : Prod n :=
  ⟨prodMat P Q A.M, prodMat P Q A.C, prodMat P Q A.K⟩

/-- Entry `(i, j)` of `(P + i Q) (K + i ω C − ω² M)` as a polynomial in `ω − ω₀`. -/
def Prod.poly (Y : Prod n) (ω₀ : Int) (i j : Fin n) : CPoly :=
  quadPoly ω₀ Y.K[i][j] Y.C[i][j] Y.M[i][j]

/-- Sum over the uncertain values: half its range times the bound `f` of its effect. -/
def sumParts (f : Prod n → Int) : List (Prod n) → List Int → Int
  | Y :: Ys, r :: rs => r * f Y + sumParts f Ys rs
  | _, _ => 0

/-- The error of the approximate response `z` in the equations of load `F`, for a row of the
matrices, as a polynomial in `ω − ω₀`. -/
def residual (A : ZPart n) (τ : Int) (F : ZTriple n) (ω₀ : Int) (z : Vector CPoly n)
    (i : Fin n) : CPoly :=
  addP (realPoly ω₀ (τ * F.a₀[i]) (τ * F.a₁[i]) (τ * F.a₂[i]))
    (negP (sumP fun j : Fin n => mulP (realPoly ω₀ A.K[i][j] A.C[i][j] A.M[i][j]) z[j]))

/-- The largest of `f 0, …, f (n − 1)`, and 0. -/
def maxOver (f : Fin n → Rat) : Rat := (List.finRange n).foldr (fun i a => max (f i) a) 0

/-- Sum of whole numbers. -/
def sumZ (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

/-- The factor by which one correction step shrinks an error, everywhere in the box: row by row,
`|I − Y D| w ≤ q w`, with `Y = (P + i Q) / σ` and `D = K + i ω C − ω² M`. -/
def factor (l : Leaf n) (Yc : Prod n) (Ys : List (Prod n)) : Rat :=
  maxOver fun i : Fin n => ((sumZ fun j : Fin n =>
    (bnd2 l.H (addP [⟨if i = j then l.σ else 0, 0⟩] (negP (Yc.poly l.W i j))) +
      sumParts (fun Y => bnd2 l.H (Y.poly l.W i j)) Ys l.R) * l.w[j] : Int) : Rat) /
        ((2 * l.σ * l.w[i] : Int) : Rat)

/-- The error `ρ` of the approximate response `z` of load `F` before correction: row `i` of
`Y (F − D z)` is at most `ρ wᵢ`, everywhere in the box. -/
def solError (l : Leaf n) (A : ZPart n) (Ys : List (Prod n)) (F : ZTriple n)
    (z : Vector CPoly n) : Rat :=
  let r : Vector CPoly n := Vector.ofFn (residual A l.τ F l.W z)
  maxOver fun i : Fin n =>
    ((bnd2 l.H (sumP fun j : Fin n => mulP [⟨l.P[i][j], l.Q[i][j]⟩] r[j]) +
      sumParts (fun Y => bnd2 l.H (sumP fun j : Fin n => mulP (Y.poly l.W i j) z[j])) Ys l.R :
        Int) : Rat) / ((2 * l.σ * l.w[i] : Int) : Rat)

/-- An output of the approximate response, as a polynomial in `ω − ω₀`. -/
def outPoly (o : ZTriple n) (ω₀ : Int) (z : Vector CPoly n) : CPoly :=
  sumP fun i : Fin n => mulP (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) z[i]

/-- The largest effect on output `o` of errors of at most `e w`. -/
def outError (o : ZTriple n) (ω₀ h : Int) (w : Vector Int n) (e : Rat) : Rat :=
  ((sumZ fun i : Fin n => bnd2 h (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) * w[i] : Int) : Rat) * e / 2

/-- Every load has its approximate response, and every output stays within its limit, with the
error of the response added (`q` is the factor of `factor`, `c` the change of units of the
outputs). -/
def solsOk (l : Leaf n) (A : ZPart n) (Ys : List (Prod n)) (outs : List (ZTriple n × Rat))
    (q c : Rat) : List (ZTriple n) → List (Vector CPoly n) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | F :: Fs, z :: sols =>
    let e := solError l A Ys F z / (1 - q)
    (outs.all fun o =>
      hullOk l.H (outPoly o.1 l.W z) (c * o.2 - outError o.1 l.W l.H l.w e)) &&
      solsOk l A Ys outs q c Fs sols

/-- The units of a leaf are positive, and its middles and widths are those of the box. -/
def unitsOk (b : Box) (l : Leaf n) : Bool :=
  decide (0 < l.μ ∧ 0 < l.ν ∧ 0 < l.σ ∧ 0 < l.τ) && decide ((l.W : Rat) = l.μ * mid b.om) &&
    decide ((l.H : Rat) = l.μ * rad b.om) &&
    allPairs (fun (t : Int) I => decide ((t : Rat) = l.ν * mid I)) l.T b.ps &&
    allPairs (fun (r : Int) I => decide ((r : Rat) = l.ν * rad I)) l.R b.ps

/-- The matrices in the middle of a box, in the units of the leaf. -/
def Leaf.centre (l : Leaf n) (Z : ZSystem n) : ZPart n :=
  ((Z.base.scale l.ν 1).combine Z.parts l.T).scale 1 l.μ

/-- The check of one box: for every frequency and every uncertain value in it, each load has one
steady response, and every output stays within its limit. -/
def leafOk (S : System n) (Z : ZSystem n) (b : Box) (l : Leaf n) : Bool :=
  let A := l.centre Z
  let Ys := Z.parts.map fun B => prod l.P l.Q (B.scale 1 l.μ)
  let q := factor l (prod l.P l.Q A) Ys
  unitsOk b l && (List.finRange n).all (fun i : Fin n => decide (0 < l.w[i])) && decide (q < 1) &&
    solsOk l A Ys ((Z.outs.map (·.scale 1 l.μ)).zip (S.outs.map (·.limit))) q
      (Z.L * (l.μ * l.μ) * l.τ) (Z.loads.map (·.scale l.ν l.μ)) l.sols

/-! ### Cutting the box -/

/-- The part of `b` with frequencies up to `m`. -/
def Box.below (b : Box) (m : Rat) : Box := { b with om := ⟨b.om.lo, m⟩ }

/-- The part of `b` with frequencies from `m` on. -/
def Box.above (b : Box) (m : Rat) : Box := { b with om := ⟨m, b.om.hi⟩ }

/-- The part of `b` with uncertain value `j` up to `m`. -/
def Box.lower (b : Box) (j : Nat) (m : Rat) : Box :=
  { b with ps := b.ps.modify j fun I => ⟨I.lo, m⟩ }

/-- The part of `b` with uncertain value `j` from `m` on. -/
def Box.upper (b : Box) (j : Nat) (m : Rat) : Box :=
  { b with ps := b.ps.modify j fun I => ⟨m, I.hi⟩ }

/-- The box is cut into boxes that all pass the check. The checker builds the proof while it
searches, so nothing has to be stored or checked again. -/
inductive Covered (S : System n) (Z : ZSystem n) : Box → Prop
  /-- One box that passes. -/
  | leaf (b : Box) (l : Leaf n) (h : leafOk S Z b l = true) : Covered S Z b
  /-- The frequencies cut at `m`. -/
  | cutFreq (b : Box) (m : Rat) (h₁ : Covered S Z (b.below m)) (h₂ : Covered S Z (b.above m)) :
    Covered S Z b
  /-- Uncertain value `j` cut at `m`. -/
  | cutPar (b : Box) (j : Nat) (m : Rat) (h₁ : Covered S Z (b.lower j m))
    (h₂ : Covered S Z (b.upper j m)) : Covered S Z b

end Response

end Englib
