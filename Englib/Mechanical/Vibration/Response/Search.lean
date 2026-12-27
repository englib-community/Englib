/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.FloatInverse
public import Englib.Mechanical.Vibration.Response.Defs

/-!
# Response over a whole band of frequencies: the search

The checker finds its own proof that a machine keeps its limits over a band (`Response.Covered`):
this module searches it. It tries a box; when the check fails, it cuts the box in two, along the
range that matters most. The guesses come from floating-point numbers and are not trusted: the
result of `Response.search` carries a proof made of checks with exact fractions.

When an output goes over its limit in the middle of a box, the search looks for the top of that peak
and stops with it (`Response.Peak`); the size of the peak is confirmed with fractions.

## Main definitions

* `Response.guess`: the numbers for one box, from floating point.
* `Response.search`: the search, whose result holds a proof of `Response.Covered`.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Response

open Approx

variable {n : Nat}

/-- The matrices of a part in floating point, row by row. -/
structure PartF where
  /-- Mass. -/
  M : FloatArray
  /-- Damping. -/
  C : FloatArray
  /-- Stiffness. -/
  K : FloatArray

/-- A matrix in floating point, row by row. -/
def matF (A : Fin n → Fin n → Rat) : FloatArray :=
  tab (n * n) fun k => if h : k / n < n ∧ k % n < n then
    TrigBounds.toFloat (A ⟨k / n, h.1⟩ ⟨k % n, h.2⟩) else 0

/-- A vector in floating point. -/
def vecF (v : Fin n → Rat) : FloatArray :=
  tab n fun k => if h : k < n then TrigBounds.toFloat (v ⟨k, h⟩) else 0

/-- A part in floating point. -/
def partF (A : Part n) : PartF := ⟨matF A.M, matF A.C, matF A.K⟩

/-- Three vectors of a load or an output, in floating point. -/
abbrev TripleF := FloatArray × FloatArray × FloatArray

/-- The machine in floating point. -/
structure SystemF where
  /-- The matrices when every uncertain value is 0. -/
  base : PartF
  /-- What the uncertain values add. -/
  parts : List PartF
  /-- The loads. -/
  loads : List TripleF
  /-- The outputs, with their limits. -/
  outs : List (TripleF × Float)

/-- The machine in floating point. -/
def systemF (S : System n) : SystemF where
  base := partF S.base
  parts := S.parts.map partF
  loads := S.loads.map fun F => (vecF F.f₀, vecF F.f₁, vecF F.f₂)
  outs := S.outs.map fun o => ((vecF o.c₀, vecF o.c₁, vecF o.c₂), TrigBounds.toFloat o.limit)

/-- `a + Σⱼ xⱼ bⱼ`, entry by entry. -/
def lin (a : FloatArray) (bs : List (Float × FloatArray)) : FloatArray :=
  tab a.size fun k => bs.foldl (fun s b => s + b.1 * b.2.get! k) (a.get! k)

/-- A complex matrix or vector in floating point. -/
structure CF where
  /-- Real parts. -/
  re : FloatArray
  /-- Imaginary parts. -/
  im : FloatArray

/-- The matrices at the uncertain values `p`. -/
def SystemF.centre (F : SystemF) (p : List Float) : PartF :=
  let z := p.zip F.parts
  ⟨lin F.base.M (z.map fun e => (e.1, e.2.M)), lin F.base.C (z.map fun e => (e.1, e.2.C)),
    lin F.base.K (z.map fun e => (e.1, e.2.K))⟩

/-- The inverse of `K + i ω C − ω² M`. -/
def inverseAt (n : Nat) (A : PartF) (ω : Float) : Option CF := do
  let re := fun i j => A.K.get! (i * n + j) - ω * ω * A.M.get! (i * n + j)
  let im := fun i j => ω * A.C.get! (i * n + j)
  let b ← inverse (2 * n) <| tab (4 * n * n) fun k =>
    let i := k / (2 * n)
    let j := k % (2 * n)
    if i < n then (if j < n then re i j else -im i (j - n))
    else (if j < n then im (i - n) j else re (i - n) (j - n))
  return ⟨tab (n * n) fun k => b.get! (k / n * (2 * n) + k % n),
    tab (n * n) fun k => b.get! ((k / n + n) * (2 * n) + k % n)⟩

/-- A load or an output at the frequency `ω`: `f₀ + i ω f₁ − ω² f₂`. -/
def tripleAt (n : Nat) (f : TripleF) (ω : Float) : CF :=
  ⟨tab n fun i => f.1.get! i - ω * ω * f.2.2.get! i, tab n fun i => ω * f.2.1.get! i⟩

/-- A complex matrix times a complex vector. -/
def CF.mulVec (n : Nat) (Y v : CF) : CF :=
  let a := Approx.mulVec n Y.re v.re
  let b := Approx.mulVec n Y.im v.im
  let c := Approx.mulVec n Y.re v.im
  let d := Approx.mulVec n Y.im v.re
  ⟨tab n fun i => a.get! i - b.get! i, tab n fun i => c.get! i + d.get! i⟩

/-- The modulus of `Σᵢ cᵢ zᵢ`. -/
def dotAbs (n : Nat) (c z : CF) : Float := Id.run do
  let mut x := 0
  let mut y := 0
  for i in [0:n] do
    x := x + c.re.get! i * z.re.get! i - c.im.get! i * z.im.get! i
    y := y + c.re.get! i * z.im.get! i + c.im.get! i * z.re.get! i
  return (x * x + y * y).sqrt

/-- An output under a load at one frequency. -/
structure Peak where
  /-- Circular frequency (rad/s). -/
  om : Rat
  /-- Uncertain values. -/
  ps : List Rat
  /-- Number of the load, from 0. -/
  load : Nat
  /-- Number of the output, from 0. -/
  out : Nat
  /-- Amplitude (floating point). -/
  amp : Float
  /-- Amplitude divided by the limit. -/
  ratio : Float

/-- The largest amplitude, compared with its limit, for the given responses at `ω`. -/
def largest (n : Nat) (F : SystemF) (ω : Float) (zs : List CF) (om : Rat) (ps : List Rat) :
    Peak := Id.run do
  let mut best : Peak := ⟨om, ps, 0, 0, 0, -1⟩
  for z in zs, l in [0:zs.length] do
    for o in F.outs, k in [0:F.outs.length] do
      let a := dotAbs n (tripleAt n o.1 ω) z
      if a / o.2 > best.ratio then best := ⟨om, ps, l, k, a, a / o.2⟩
  return best

/-- The guess for one box. -/
structure Guess (n : Nat) where
  /-- The numbers to check. -/
  leaf : Leaf n
  /-- The factor by which a correction shrinks an error, in floating point. -/
  factor : Float
  /-- How much each range matters: the frequency first, then the uncertain values. -/
  effects : List Float
  /-- The largest amplitude in the middle of the box. -/
  peak : Peak

/-- Binary digits kept in the guesses. -/
def bits : Nat := 44

/-- `2ᵏ` for the largest `k ≥ 0` with `2ᵏ top` below `2^digits`. -/
def unitFor (digits : Nat) (top : Float) : Int := 2 ^ (places digits top).toNat

/-- `x` times `2ᵏ`, the given unit, rounded to a whole number. -/
def toInt (unit : Int) (x : Float) : Int :=
  let y := x.scaleB unit.natAbs.log2
  -- Numbers above 2⁶² are cut to 62 binary digits first.
  let e : Int := if y.abs < 1e18 then 0 else y.abs.log2.ceil.toInt64.toInt - 60
  (y.scaleB (-e)).round.toInt64.toInt * 2 ^ e.toNat

/-- The sizes of the entries of `Y (K + i ω C − ω² M)`, for a part. -/
def sizes (n : Nat) (Y : CF) (B : PartF) (ω : Float) : FloatArray :=
  let km := lin B.K [(-(ω * ω), B.M)]
  let a := mul n Y.re km
  let b := mul n Y.im B.C
  let c := mul n Y.im km
  let d := mul n Y.re B.C
  tab (n * n) fun k =>
    let x := a.get! k - ω * b.get! k
    let y := c.get! k + ω * d.get! k
    (x * x + y * y).sqrt

/-- The numbers for one box: the inverse in the middle, the response of each load as a cubic
polynomial in `ω − ω₀` (Taylor), and sizes of the errors in which corrections shrink. -/
def guess (L : Int) (F : SystemF) (b : Box) : Option (Guess n) := do
  let ω := TrigBounds.toFloat (mid b.om)
  let h := TrigBounds.toFloat (rad b.om)
  let p := b.ps.map mid
  let rs := b.ps.map fun I => TrigBounds.toFloat (rad I)
  let A := F.centre (p.map TrigBounds.toFloat)
  let Y ← inverseAt n A ω
  -- `Y (−2 ω M + i C)` and `Y M`.
  let am := mul n Y.re A.M
  let bm := mul n Y.im A.M
  let ac := mul n Y.re A.C
  let bc := mul n Y.im A.C
  let eω := tab (n * n) fun k =>
    let x := -2 * ω * am.get! k - bc.get! k
    let y := ac.get! k - 2 * ω * bm.get! k
    h * (x * x + y * y).sqrt + h * h * (am.get! k * am.get! k + bm.get! k * bm.get! k).sqrt
  let es := (rs.zip F.parts).map fun e =>
    let s := sizes n Y e.2 ω
    tab (n * n) fun k => e.1 * s.get! k
  let all := lin eω (es.map fun e => (1, e))
  -- The responses.
  let m2 : FloatArray := tab n fun _ => 0
  let step := fun (f z y : CF) =>
    let mr := mulVec n A.M z.re
    let mi := mulVec n A.M z.im
    let cr := mulVec n A.C z.re
    let ci := mulVec n A.C z.im
    let nr := mulVec n A.M y.re
    let ni := mulVec n A.M y.im
    Y.mulVec n ⟨tab n fun i => f.re.get! i + 2 * ω * mr.get! i + ci.get! i + nr.get! i,
      tab n fun i => f.im.get! i + 2 * ω * mi.get! i - cr.get! i + ni.get! i⟩
  let zero : CF := ⟨m2, m2⟩
  let sols := F.loads.map fun f =>
    let z₀ := Y.mulVec n (tripleAt n f ω)
    let z₁ := step ⟨tab n fun i => -2 * ω * f.2.2.get! i, f.2.1⟩ z₀ zero
    let z₂ := step ⟨tab n fun i => -f.2.2.get! i, m2⟩ z₁ z₀
    [z₀, z₁, z₂, step zero z₂ z₁]
  let v := tab n fun i => sols.foldl (fun s z => match z with
    | z₀ :: _ => s + (z₀.re.get! i).abs + (z₀.im.get! i).abs
    | [] => s) 0
  let w := growth n all v
  let q := stretch n all w
  -- Everything in whole numbers.
  let lcm := fun (a : Nat) (I : Interval Rat) => a.lcm ((mid I).den.lcm (rad I).den)
  let μ : Int := lcm 1 b.om
  let ν : Int := ((b.ps.foldl lcm 1 : Nat) : Int)
  let whole := fun (c : Int) (x : Rat) => (c * x).num
  let H := whole μ (rad b.om)
  let μF := Float.ofInt μ
  let Λ := Float.ofInt (L * ν) * μF * μF
  let σ := unitFor bits (max (top Y.re) (top Y.im) / Λ)
  let zmatF := fun (a : FloatArray) => zmat fun i j => toInt σ (a.get! (i * n + j) / Λ)
  let P := zmatF Y.re
  let Q := zmatF Y.im
  let z0 := sols.foldl (fun s z => match z with
    | z₀ :: _ => max s (max (top z₀.re) (top z₀.im))
    | [] => s) 0
  let τ := unitFor (bits + 3 * (H.natAbs.log2 + 1)) z0
  let zq : List (Vector CPoly n) := sols.map fun z => Vector.ofFn fun i =>
    (z.foldl (fun (r : CPoly × Float) c =>
      (⟨toInt τ (c.re.get! i * r.2), toInt τ (c.im.get! i * r.2)⟩ :: r.1, r.2 / μF)) ([], 1)
      ).1.reverse
  let wz : Vector Int n := Vector.ofFn fun i => max 1 (toInt (2 ^ 30) (w.get! i / top w))
  return {
    leaf := ⟨μ, ν, σ, τ, whole μ (mid b.om), H, b.ps.map fun I => whole ν (mid I),
      b.ps.map fun I => whole ν (rad I), P, Q, wz, zq⟩
    factor := q
    effects := stretch n eω w :: es.map fun e => stretch n e w
    peak := largest n F ω (sols.map fun z => z.headD zero) (mid b.om) p }

/-- The largest amplitude at one frequency, in floating point. -/
def peakAt (n : Nat) (F : SystemF) (ps : List Rat) (om : Rat) : Option Peak := do
  let ω := TrigBounds.toFloat om
  let Y ← inverseAt n (F.centre (ps.map TrigBounds.toFloat)) ω
  return largest n F ω (F.loads.map fun f => Y.mulVec n (tripleAt n f ω)) om ps

/-- Steps of `climb`. -/
def climbSteps : Nat := 60

/-- From an amplitude over its limit, climb to the top of its peak, within the range `I`. -/
def climb (n : Nat) (F : SystemF) (I : Interval Rat) (start : Peak) (width : Rat) :
    Peak := Id.run do
  let mut best := start
  let mut s := width
  for _ in [0:climbSteps] do
    let mut moved := false
    for x in [best.om - s, best.om + s] do
      if I.lo ≤ x ∧ x ≤ I.hi then
        if let some p := peakAt n F best.ps x then
          if p.ratio > best.ratio then
            best := p
            moved := true
            break
    if !moved then s := s / 2
  return best

/-- The amplitude at one frequency, shown over its limit with exact fractions. -/
def confirm (S : System n) (Z : ZSystem n) (F : SystemF) (p : Peak) : Bool :=
  let b : Box := ⟨⟨p.om, p.om⟩, p.ps.map fun x => ⟨x, x⟩⟩
  match (guess Z.L F b : Option (Guess n)), Z.loads[p.load]?, Z.outs[p.out]?, S.outs[p.out]? with
  | some g, some f, some o, some o' =>
    let l := g.leaf
    let A := l.centre Z
    let Ys := Z.parts.map fun B => prod l.P l.Q (B.scale 1 l.μ)
    let q := factor l (prod l.P l.Q A) Ys
    let o := o.scale 1 l.μ
    match l.sols[p.load]? with
    | some z =>
      let e := solError l A Ys (f.scale l.ν l.μ) z / (1 - q)
      let r := Z.L * (l.μ * l.μ) * l.τ * o'.limit + outError o l.W 0 l.w e
      let y := (outPoly o l.W z).getD 0 .zero
      unitsOk b l && (List.finRange n).all (fun i => decide (0 < l.w[i])) && decide (q < 1) &&
        decide (r * r < y.nsq)
    | none => false
  | _, _, _, _ => false

/-- Why the search stopped without a proof. -/
inductive Stop where
  /-- An output is over its limit. -/
  | over (p : Peak)
  /-- No more boxes allowed, or a box too small; the box that was left, and the largest amplitude
  in its middle. -/
  | budget (b : Box) (p : Option Peak)

/-- A proof for a box, and what was seen on the way. -/
structure Found (S : System n) (Z : ZSystem n) (b : Box) where
  /-- Boxes still allowed. -/
  left : Nat
  /-- The largest amplitude seen (in the middle of the boxes), compared with its limit. -/
  peak : Peak
  /-- **Proof** that the box is covered. -/
  ok : Covered S Z b

/-- The peak with the larger ratio. -/
def Peak.max (a b : Peak) : Peak := if b.ratio > a.ratio then b else a

/-- A box whose factor is above this is cut without trying the check. -/
def tryFactor : Float := 0.95

/-- The position of the largest number of a list. -/
def argmax (l : List Float) : Nat := Id.run do
  let mut best := -1.0
  let mut k := 0
  for x in l, i in [0:l.length] do
    if x > best then
      best := x
      k := i
  return k

/-- A point near the middle of a range, on a grid of about a twentieth of its width: the numbers of
the boxes then stay short. -/
def cutPoint (I : Interval Rat) : Rat :=
  let w := rad I
  -- The power of two just below `w / 8`.
  let e : Int := (w.num.natAbs.log2 : Int) - w.den.log2 - 4
  let g : Rat := if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) else 1 / ((2 ^ (-e).toNat : Nat) : Rat)
  (mid I / g).floor * g

/-- The search: try the box, or cut it in two along the range that matters most. The frequency
counts squared: the response is followed to third order in it, but only bounded in the others. -/
def go (S : System n) (Z : ZSystem n) (F : SystemF) (band : Interval Rat) :
    (depth left : Nat) → (b : Box) → Except Stop (Found S Z b)
  | 0, _, b => .error (.budget b none)
  | _, 0, b => .error (.budget b none)
  | depth + 1, left + 1, b =>
    let g : Option (Guess n) := guess Z.L F b
    match g with
    | some g =>
      if g.peak.ratio > 1 && confirm S Z F g.peak then
        let c := climb n F band g.peak (rad b.om)
        .error (.over (if confirm S Z F c then c else g.peak))
      else if h : g.factor < tryFactor ∧ leafOk S Z b g.leaf = true then
        .ok ⟨left, g.peak, .leaf b g.leaf h.2⟩
      else
        let j := argmax (g.effects.mapIdx fun i x => if i == 0 then x * x else x)
        cut depth left b j (some g.peak)
    | none => cut depth left b 0 none
where
  /-- Cut the box and search both parts. -/
  cut (depth left : Nat) (b : Box) (j : Nat) (p : Option Peak) : Except Stop (Found S Z b) :=
    if left < 2 then .error (.budget b p) else
    match j with
    | 0 => do
      let m := cutPoint b.om
      let f₁ ← go S Z F band depth left (b.below m)
      let f₂ ← go S Z F band depth f₁.left (b.above m)
      return ⟨f₂.left, f₁.peak.max f₂.peak, .cutFreq b m f₁.ok f₂.ok⟩
    | j + 1 => do
      let m := cutPoint (b.ps.getD j ⟨0, 0⟩)
      let f₁ ← go S Z F band depth left (b.lower j m)
      let f₂ ← go S Z F band depth f₁.left (b.upper j m)
      return ⟨f₂.left, f₁.peak.max f₂.peak, .cutPar b j m f₁.ok f₂.ok⟩

/-- A box is cut at most this many times in a row. -/
def maxDepth : Nat := 80

/-- The least common multiple of the denominators of a list. -/
def lcmDen (l : List Rat) : Nat := l.foldl (fun a x => a.lcm x.den) 1

/-- The numbers of a part, row by row. -/
def Part.numbers (A : Part n) : List Rat :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => [A.M i j, A.C i j, A.K i j]

/-- The machine with all its numbers multiplied by a common factor that makes them whole. -/
def System.whole (S : System n) : ZSystem n :=
  let vec := fun (v : Fin n → Rat) => (List.finRange n).map v
  let L : Nat := lcmDen <| S.base.numbers ++ S.parts.flatMap Part.numbers ++
    S.loads.flatMap (fun F => vec F.f₀ ++ vec F.f₁ ++ vec F.f₂) ++
    S.outs.flatMap fun o => vec o.c₀ ++ vec o.c₁ ++ vec o.c₂
  let z := fun (x : Rat) => ((L : Rat) * x).num
  let m := fun (A : Fin n → Fin n → Rat) => zmat fun i j => z (A i j)
  let part := fun (A : Part n) => (⟨m A.M, m A.C, m A.K⟩ : ZPart n)
  let v := fun (a : Fin n → Rat) => Vector.ofFn fun i => z (a i)
  ⟨L, part S.base, S.parts.map part, S.loads.map fun F => ⟨v F.f₀, v F.f₁, v F.f₂⟩,
    S.outs.map fun o => ⟨v o.c₀, v o.c₁, v o.c₂⟩⟩

/-- **Search a proof** that every output stays within its limit in the whole box, with at most
`pieces` boxes. `Z` holds the numbers of `S` made whole. -/
def search (S : System n) (Z : ZSystem n) (b : Box) (pieces : Nat) : Except Stop (Found S Z b) :=
  go S Z (systemF S) b.om maxDepth pieces b

end Response

end Englib
