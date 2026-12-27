/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.FloatInverse
public import Englib.Mechanical.Linkage.Force.Defs

/-!
# Forces in a planar linkage: the search

The checker finds its own proof that the forces keep their limits over a piece of the turn
(`Linkage.ForceCovered`): the inverses in the middle of a part come from floating point, velocities,
accelerations and reactions are written as polynomials (power series), and a part that does not pass
is cut in two. Nothing here is trusted.

## Main definitions

* `Linkage.forceSearch`: the parts of a piece, with a proof, or why it stops.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Linkage

open Approx Track

variable {n m B : Nat}

/-- A coefficient of a track, in floating point. -/
def coef (t : Track) (k : Nat) : Float := (Float.ofInt (t.c.getD k 0)).scaleB (-60)

/-- The inverse of a matrix of tracks in the middle, in floating point. -/
def middleInverse (A : Fin m → Fin m → Track) : Option FloatArray :=
  inverse m <| tab (m * m) fun k => if h : k / m < m ∧ k % m < m then
    coef (A ⟨k / m, h.1⟩ ⟨k % m, h.2⟩) 0 else 0

/-- The solution of `A u = b` as a power series, with sizes for its errors. -/
def seriesGuess (A : Fin m → Fin m → Track) (b : Fin m → Track) (Y : FloatArray) : Guess m :=
  -- The coefficients of the matrix, order by order.
  let As : Array FloatArray := (Array.range keep).map fun o =>
    tab (m * m) fun k => if h : k / m < m ∧ k % m < m then
      coef (A ⟨k / m, h.1⟩ ⟨k % m, h.2⟩) o else 0
  let us : Array FloatArray := Id.run do
    let mut us : Array FloatArray := #[]
    for o in [0:keep] do
      let mut r := tab m fun k => if h : k < m then coef (b ⟨k, h⟩) o else 0
      for i in [1:o + 1] do
        let d := mulVec m (As.getD i default) (us.getD (o - i) default)
        let r' := r
        r := tab m fun k => r'.get! k - d.get! k
      us := us.push (mulVec m Y r)
    return us
  -- How much each entry varies, its error included.
  let D := tab (m * m) fun k => if h : k / m < m ∧ k % m < m then
    let t := A ⟨k / m, h.1⟩ ⟨k % m, h.2⟩
    (Float.ofInt (size (t.c.drop 1) + t.e)).scaleB (-60) else 0
  let vary := Approx.mul m (tab (m * m) fun k => (Y.get! k).abs) D
  let w := growth m vary (us.getD 0 default)
  { Y := Vector.ofFn fun i => Vector.ofFn fun k => toInt one (Y.get! (i * m + k))
    u := Vector.ofFn fun i => us.toList.map fun u => toInt one (u.get! i)
    w := Vector.ofFn fun i => max 1 (toInt (2 ^ 30) (w.get! i / top w)) }

/-- The largest value seen of the quantity of each limit, with the angle in degrees; for a limit
with two sides, the value nearest to its limit. -/
abbrev Seen := List (Float × Float)

/-- How much of a bound the value `v` uses, above 1 when it is over it: an upper bound (`up`) or a
lower one. -/
def useOf (v : Float) (up : Bool) : Option Rat → Float
  | none => 0
  | some b =>
    let b := TrigBounds.toFloat b
    if b != 0 && (b > 0) == up then v / b
    else if (if up then v > b else v < b) then 2 else 0

/-- The value of a limit's quantity in the middle of a part, and how much of the limit it uses
(above 1 when it is over): sizes, reactions, speeds. -/
def ForceLimit.middle (t : State n) (ω : Float) (u : Vector Track m) (l : ForceLimit n m) :
    Float × Float :=
  let size := fun (x y : Track) => (coef x 0 * coef x 0 + coef y 0 * coef y 0).sqrt
  -- Of a rod: the moment of a vector along it, against the square of its length.
  let turn := fun (dx dy : Form n) (x y : Track) (L : Rat) =>
    (coef (((t.pos dx).mul y).sub ((t.pos dy).mul x)) 0).abs / TrigBounds.toFloat (L * L)
  let (v, lo, hi) := match l with
    | .size cx cy hi => (size (combineT cx u) (combineT cy u), none, some hi)
    | .value c lo hi => (coef (combineT c u) 0, lo, hi)
    | .speed x y hi => (ω * size (t.vel x) (t.vel y), none, some hi)
    | .accel x y hi => (ω * ω * size (t.acc x) (t.acc y), none, some hi)
    | .spin dx dy L hi => (ω * turn dx dy (t.vel dx) (t.vel dy) L, none, some hi)
    | .spinAccel dx dy L hi => (ω * ω * turn dx dy (t.acc dx) (t.acc dy) L, none, some hi)
  (v, max (useOf v false lo) (useOf v true hi))

/-- What is computed for a part of a piece: the guess to check, and for each limit the value in the
middle, the part of the limit that it uses, and the angle in degrees. -/
def forceGuess (S : System n) (M : Machine n B) (Ls : List (ForceLimit n (3 * B))) (ω₀ ω₁ : Rat)
    (p : Piece n) (r : Rat) (k : Nat) (d h : Rat) :
    Option (ForceGuess n (3 * B) × List (Float × Float × Float)) := do
  let t₀ := stateStart p r k d h
  let J := slopesT S t₀
  let A : Fin n → Fin n → Track := fun k j => J[k][j]
  let Y ← middleInverse A
  let bv := fun k : Fin n => ((S.m k).d1T t₀).times (-1)
  let gv := seriesGuess A bv Y
  let v ← gv.solve A bv
  let t₁ : State n := { t₀ with v := v }
  let ba := fun k : Fin n => ((S.m k).d2T t₁).times (-1)
  let ga := seriesGuess A ba Y
  let a ← ga.solve A ba
  let t : State n := { t₁ with a := a }
  let E : Vector (Vector Track (3 * B)) (3 * B) := Vector.ofFn fun k => Vector.ofFn fun j =>
    M.entry t k j
  let W : Fin (3 * B) → Fin (3 * B) → Track := fun k j => E[k][j]
  let Z ← middleInverse W
  let ω := TrigBounds.toFloat ω₁
  let φ := coef t.φ 0
  let mut us : List (Guess (3 * B)) := []
  let mut seen : List (Float × Float × Float) := Ls.map fun _ => (0, -1, φ)
  for q in casesOf M t.φ ω₀ ω₁ do
    let rhs : Vector Track (3 * B) := Vector.ofFn fun i =>
      M.rhsT t (t.φ.sub (ofRat (360 * q.z))) q.sector.loads q.ω₂ i
    let g := seriesGuess W (fun i => rhs[i]) Z
    us := us ++ [g]
    -- The middle of the part may lie outside the sector of the case.
    let ψ := φ - 360 * Float.ofInt q.z
    if TrigBounds.toFloat q.sector.lo ≤ ψ && ψ ≤ TrigBounds.toFloat q.sector.hi then
      let u : Vector Track (3 * B) := Vector.ofFn fun i => ⟨g.u[i], 0⟩
      seen := (seen.zip Ls).map fun (s, l) =>
        let (v, part) := l.middle t ω u
        if part > s.2.1 then (v, part, φ) else s
  return (⟨gv, ga, us⟩, seen)

/-- Why the search stopped. -/
inductive ForceStop where
  /-- A limit is broken: its number, the value and the angle in degrees. -/
  | over (limit : Nat) (value angle : Float)
  /-- No proof was found near this angle; the limit that is nearest to its bound. -/
  | stuck (limit : Nat) (value angle : Float)

/-- Keep, for each limit, the value that uses most of it. -/
def merge (a b : List (Float × Float × Float)) : List (Float × Float × Float) :=
  if a.isEmpty then b else if b.isEmpty then a else
    (a.zip b).map fun (x, y) => if y.2.1 > x.2.1 then y else x

/-- The limit that uses most of its bound. -/
def nearest (l : List (Float × Float × Float)) : Nat × Float × Float × Float :=
  (l.zipIdx).foldl (fun b (x, i) => if x.2.1 > b.2.2.1 then (i, x) else b) (0, 0, -1, 0)

/-- Part of a limit above which it counts as broken in floating point. -/
def surelyOver : Float := 1 + 1e-7

/-- Parts of a piece are cut at most this many times. -/
def cutDepth : Nat := 14

/-- **The parts of a piece**, with a proof. -/
def forceSearch (S : System n) (M : Machine n B) (Ls : List (ForceLimit n (3 * B)))
    (ω₀ ω₁ : Rat) (p : Piece n) (r : Rat) (k : Nat) :
    (depth : Nat) → (lo hi : Rat) → Except ForceStop
      { _s : List (Float × Float × Float) // ForceCovered S M Ls ω₀ ω₁ p r k lo hi }
  | 0, lo, hi =>
    let s := (forceGuess S M Ls ω₀ ω₁ p r k ((lo + hi) / 2) ((hi - lo) / 2)).map (nearest ·.2)
    let (i, v, _, φ) := s.getD (0, 0, 0, 0)
    .error (.stuck i v φ)
  | depth + 1, lo, hi =>
    let cut (seen : List (Float × Float × Float)) :=
      let m := (lo + hi) / 2
      match forceSearch S M Ls ω₀ ω₁ p r k depth lo m with
      | .error e => .error e
      | .ok a => match forceSearch S M Ls ω₀ ω₁ p r k depth m hi with
        | .error e => .error e
        | .ok b => .ok ⟨merge seen (merge a.1 b.1), .cut lo hi m a.2 b.2⟩
    match forceGuess S M Ls ω₀ ω₁ p r k ((lo + hi) / 2) ((hi - lo) / 2) with
    | none => cut []
    | some (g, seen) =>
      let (i, v, part, φ) := nearest seen
      if part > surelyOver then .error (.over i v φ)
      else if h : forceLeafOk S M Ls ω₀ ω₁ p r k ((lo + hi) / 2) ((hi - lo) / 2) g = true then
        .ok ⟨seen, .leaf lo hi g h⟩
      else cut seen

/-- The same for every piece of a chain. -/
def forceSearchAll (S : System n) (M : Machine n B) (Ls : List (ForceLimit n (3 * B)))
    (ω₀ ω₁ : Rat) : (l : List (Nat × Piece n)) → Except ForceStop
      { _s : List (Float × Float × Float) // ∀ e ∈ l,
        ForceCovered S M Ls ω₀ ω₁ e.2 (e.2.tight S) e.1 (-e.2.h) e.2.h }
  | [] => .ok ⟨[], by simp⟩
  | e :: l =>
    let r : { r : Rat // r = e.2.tight S } := ⟨e.2.tight S, rfl⟩
    match forceSearch S M Ls ω₀ ω₁ e.2 r.1 e.1 cutDepth (-e.2.h) e.2.h with
    | .error x => .error x
    | .ok a => match forceSearchAll S M Ls ω₀ ω₁ l with
      | .error x => .error x
      | .ok b => .ok ⟨merge a.1 b.1, fun e' h' => by
          rcases List.mem_cons.1 h' with rfl | h'
          · exact r.2 ▸ a.2
          · exact b.2 e' h'⟩

/-- Points of a piece at which `worst` looks first. -/
def worstSteps : Nat := 4

/-- How often `worst` looks closer around the largest value. -/
def worstRounds : Nat := 5

/-- The value of a limit in the middle of a part, how much of the limit it uses, and the angle. -/
def lookAt (S : System n) (M : Machine n B) (l : ForceLimit n (3 * B)) (ω₀ ω₁ : Rat)
    (x : Nat × Piece n × Rat) : Float × Float × Float :=
  match forceGuess S M [l] ω₀ ω₁ x.2.1 (x.2.1.tight S) x.1 x.2.2 (x.2.1.h / 4096) with
  | some (_, [s]) => s
  | _ => (0, -1, 0)

/-- The place that uses most of a limit, among those given. -/
def mostUsed (look : Nat × Piece n × Rat → Float × Float × Float) :
    List (Nat × Piece n × Rat) → Option ((Float × Float × Float) × Nat × Piece n × Rat)
  | [] => none
  | x :: xs =>
    let s := look x
    match mostUsed look xs with
    | none => some (s, x)
    | some b => if s.2.1 > b.1.2.1 then some (s, x) else some b

/-- Look on both sides of the best place, at half the distance each time. -/
def closer (look : Nat × Piece n × Rat → Float × Float × Float) :
    Nat → (h : Rat) → (Float × Float × Float) × Nat × Piece n × Rat → Float × Float × Float
  | 0, _, b => b.1
  | rounds + 1, h, b =>
    let (_, k, p, d) := b
    match mostUsed look [(k, p, d - h), (k, p, d + h)] with
    | some b' => closer look rounds (h / 2) (if b'.1.2.1 > b.1.2.1 then b' else b)
    | none => b.1

/-- The value of one limit that uses most of it, over the whole turn, in floating point: for the
message of a refusal. -/
def worst (S : System n) (M : Machine n B) (l : ForceLimit n (3 * B)) (ω₀ ω₁ : Rat)
    (ps : List (Nat × Piece n)) : Float × Float :=
  let look := lookAt S M l ω₀ ω₁
  let places := ps.flatMap fun (k, p) => (List.range worstSteps).map fun (i : Nat) =>
    (k, p, p.h * ((2 * i + 1 : Rat) / worstSteps - 1))
  match mostUsed look places with
  | none => (0, 0)
  | some b =>
    let s := closer look worstRounds (b.2.2.1.h / (2 * worstSteps)) b
    (s.1, s.2.2)

end Linkage

end Englib
