/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.ODE.Matrix.Defs
public import Englib.Cert.Core.ODE.AutoCoord

/-!
# Trajectory certificates (JSON)

A `trajectory` certificate gives the path that a solver computed for a system of differential
equations `x' = F(t, x, p)`, as times and states joined by straight lines. The checker proves that
*every* true solution starting near the first state stays within a computed distance of that path,
for every value of the parameters in their ranges, and that it stays within the limits.

```json
{ "kind": "trajectory", "equations": [{}], "state": ["h"],
  "parameters": [{"name": "k", "lo": {}, "hi": {}}],
  "times": [{}, {}], "states": [[{}], [{}]], "startError": {}, "radius": {},
  "low": [{}], "high": [null], "coordinates": {"P": [[{}]], "Q": [[{}]]} }
```

In each equation, inputs `0, …, n − 1` are the state values (in the order of `state`), input `n` is
the time, and inputs `n + 1, …` are the parameters. `low` and `high` (optional, `null` for no
limit) bound each state value at every time.

On each step the checker works out, with exact fractions: how far the line is from solving the
equations (the *defect*), how fast errors can grow within `radius` of the line (a *rate*, from
slope ranges; below 0 when the system damps errors), and from these the Grönwall bound on the
distance of the true solution. The distance at the end of a step is the start distance of the next.

Errors are measured by their largest value. For systems that swing (a spring, a control loop
with overshoot), that measure grows even when the system settles. Give `coordinates` instead:
two matrices with `x = P w` and `w = Q x`, in which the swing becomes a turning. The checker
proves `P Q = I` and measures errors there as one length (Pythagoras), which shrinks in a damped
swing. The equations are not rewritten: on each step the checker turns the table of slope ranges
`S` into the table `Q S P` (`Englib.Core.ODE.Matrix`).

## Main definitions

* `Cert.TrajectoryLit`, `Cert.VerifiedTrajectory`, `Cert.verifyTrajectoryJson`.
* `Cert.errorScale`: errors are rounded up to whole multiples of `1 / errorScale`.

## Main statements

* `Cert.VerifiedTrajectory.holds`: **every true solution stays within the limits at every time**.

## Tags

certificate, JSON, differential equation, trajectory, Grönwall, simulation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- New coordinates: two square matrices, rows first, with `P Q = I`. -/
structure CoordLit where
  /-- Turns new coordinates `w` into the state: `x = P w`. -/
  P : Array (Array RatLit)
  /-- Turns the state into new coordinates: `w = Q x`. -/
  Q : Array (Array RatLit)
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure TrajectoryLit where
  /-- Must be `"trajectory"`. -/
  kind : String
  /-- The right-hand sides `F`, one formula per state value (JSON trees, as for `robust`). -/
  equations : Array Json
  /-- Names of the state values. -/
  state : Array String
  /-- Parameters and their ranges (optional). -/
  parameters : Option (Array InputLit) := none
  /-- Times, increasing. -/
  times : Array RatLit
  /-- The solver's state at each time. -/
  states : Array (Array RatLit)
  /-- The solver's state at the middle of each step (optional; one fewer than `states`). The path
  then goes through the three states. Without them, the checker takes the middle from the slopes
  of the equations at both ends. -/
  midStates : Option (Array (Array RatLit)) := none
  /-- Largest distance (largest component) of the true start from the first state. -/
  startError : RatLit
  /-- Size of the tube around the path where the rate is computed. -/
  radius : RatLit
  /-- Lowest value allowed for each state value (optional, `null` for none). -/
  low : Option (Array (Option RatLit)) := none
  /-- Highest value allowed for each state value (optional, `null` for none). -/
  high : Option (Array (Option RatLit)) := none
  /-- New coordinates for systems that swing (optional): `x = P w` and `w = Q x`. -/
  coordinates : Option CoordLit := none
  /-- Let the checker find new coordinates itself (optional; used when `coordinates` is not
  given): from the linear system near the first state (`Cert.AutoCoord`). -/
  findCoordinates : Option Bool := none
  deriving FromJson, ToJson

/-- Errors are rounded up to whole multiples of `1 / errorScale` to keep the fractions short.
Rounding up keeps every bound true; it only adds at most `1 / errorScale` per step. -/
def errorScale : Nat := 10 ^ 12

/-- `q` rounded up to a whole multiple of `1 / errorScale`. -/
def roundUp (q : Rat) : Rat := (-(-(q * (errorScale : Rat))).floor : Rat) / (errorScale : Rat)

/-- A number at least `√s`, for `s ≥ 0`: a floating-point guess, rounded up and checked; if the
check fails, `(s + 1) / 2`, which is always at least `√s`. -/
def sqrtUp (s : Rat) : Rat :=
  let c := (AutoCoord.toF s).sqrt
  let q : Rat := ((c * Float.ofNat errorScale).ceil.toUInt64.toNat + 2 : Rat) / errorScale
  if s ≤ q * q then q else (s + 1) / 2

/-- What a verified certificate proves, in one of two modes: without new coordinates, errors are
measured by their largest value (`Englib.Core.ODE.Check`); with new coordinates `P`, `Q`, errors are
measured as one length in those coordinates, with slope tables (`Englib.Core.ODE.Matrix`). -/
def TrajGood {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat)
    (T : Nat → Rat)
    (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat) (E F Eps Ks : Nat → Rat)
        (EpsV : Nat → Fin n → Rat)
    (Eta : Nat → Rat) (R : Rat) (low high : Fin n → Option Rat) :
    Option ((Nat → Fin n → Fin n → Rat) × (Nat → Fin n → Fin n → Rat)) → Prop
  | none => ODEPath.TrajOkQQ fs params N T Y M C Dp δ E Eps Ks R ∧
      ODEPath.LimitsOkQQ (fun _ => 1) N Y M C E low high
  | some (P, Q) => ODEMatrix.TrajOkMQ fs P Q params N T Y M C Dp δ E F EpsV Eta Ks R ∧
      ODEMatrix.LimitsOkMQ P N Y M C E F low high

instance {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat) (T : Nat → Rat)
    (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat) (E F Eps Ks : Nat → Rat)
        (EpsV : Nat → Fin n → Rat)
    (Eta : Nat → Rat) (R : Rat) (low high : Fin n → Option Rat)
    (c : Option ((Nat → Fin n → Fin n → Rat) × (Nat → Fin n → Fin n → Rat))) :
    Decidable (TrajGood fs params N T Y M C Dp δ E F Eps Ks EpsV Eta R low high c) := by
  cases c with
  | none => unfold TrajGood; infer_instance
  | some PQ => unfold TrajGood; infer_instance

/-- A verified trajectory certificate. -/
structure VerifiedTrajectory where
  /-- Number of state values. -/
  n : Nat
  /-- The right-hand sides. -/
  fs : Fin n → Formula
  /-- Parameter ranges. -/
  params : Array (Interval Rat)
  /-- Number of steps. -/
  N : Nat
  /-- There is at least one step. -/
  hN : 0 < N
  /-- Times. -/
  T : Nat → Rat
  /-- States. -/
  Y : Nat → Fin n → Rat
  /-- Middle states of the steps. -/
  M : Nat → Fin n → Rat
  /-- Cubic part of the path of each step. -/
  C : Nat → Fin n → Rat
  /-- How many times each step's defect check is cut in half. -/
  Dp : Nat → Nat
  /-- Start error, in every state value. -/
  δ : Rat
  /-- Proved error at the start of each step (largest value, or length in the step's new
  coordinates). -/
  E : Nat → Rat
  /-- Proved error at the end of each step, in the step's coordinates (used with new
  coordinates). -/
  F : Nat → Rat
  /-- Defect on each step. -/
  Eps : Nat → Rat
  /-- Defect of each equation on each step (used with new coordinates). -/
  EpsV : Nat → Fin n → Rat
  /-- Defect on each step as a length in the new coordinates (used with new coordinates). -/
  Eta : Nat → Rat
  /-- Rate on each step (below 0 when the system damps errors). -/
  Ks : Nat → Rat
  /-- Tube size. -/
  R : Rat
  /-- Lowest values allowed. -/
  low : Fin n → Option Rat
  /-- Highest values allowed. -/
  high : Fin n → Option Rat
  /-- New coordinates of each step, if any. -/
  coords : Option ((Nat → Fin n → Fin n → Rat) × (Nat → Fin n → Fin n → Rat))
  /-- How many times the checker found new coordinates along the way, for messages. -/
  changes : Nat
  /-- Largest error of a state value, for messages. -/
  worst : Rat
  /-- **Proof**: every step passes its checks, and the widened path stays within the limits. -/
  ok : TrajGood fs params N T Y M C Dp δ E F Eps Ks EpsV Eta R low high coords

/-- The checker cuts a step's defect check in half at most this many times (16 pieces). Only
speed depends on it: the proof holds for any number of cuts. -/
def maxCut : Nat := 4

/-- The checker cuts once more only while the defect falls below this share of the last one. Only
speed depends on it. -/
def cutGain : Rat := 3 / 4

/-- The defect bound of `f` on `[a, b]` cut in half `d` times, as `ODEPath.DefectCut` checks it:
the largest, over the pieces, of the miss at the middle plus its slope in time times half the
piece (`none` if a range is missing). -/
def cutBound (f : Formula) (n : Nat) (params : Array (Interval Rat)) : Nat → Rat → Rat → Option Rat
  | 0, a, b =>
    match Formula.encloseQ (ODEPath.tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
        Formula.slopeQ (ODEPath.tbox n ⟨a, b⟩ params) n f with
    | some J, some S => some (ODECheck.absHiQ (some J) + ODECheck.absHiQ (some S) * ((b - a) / 2))
    | _, _ => none
  | d + 1, a, b => do
    let x ← cutBound f n params d a ((a + b) / 2)
    let y ← cutBound f n params d ((a + b) / 2) b
    pure (max x y)

/-- The defect, rate and end error of one step on the path through `y0`, `ym`, `y1` (computed,
then proved by `ODEPath.StepOkQ` or, with new coordinates `P`, `Q`, by `ODEMatrix.StepOkM`). -/
def stepNumbers {n : Nat} (coords : Option ((Fin n → Fin n → Rat) × (Fin n → Fin n → Rat)))
    (fs : Fin n → Formula) (params : Array (Interval Rat))
    (names : Array String) (i : Nat) (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (δ R : Rat)
    (pre : Option (Nat × Array Rat) := none) (start : Nat := 0) (tryBack : Bool := true) :
    Except String (Nat × Rat × Array Rat × Rat × Rat × Rat) := do
  let euclid := coords.isSome
  let what (k : Fin n) : String := s!"equation {names.getD k ""}"
  -- The defect: on each piece, the miss at the middle plus its slope in time times half the
  -- piece. The step is cut in half while this helps enough.
  let defects (d : Nat) : Except String (Array Rat) :=
    (List.finRange n).toArray.mapM fun k =>
      match cutBound (ODEPath.defF fs a b y0 ym yc y1 k) n params d a b with
      | some εk => pure (roundUp εk)
      | none => throw s!"step {i}: {what k} has no range along the path (a divisor range {
          ""}contains 0, a square root or a logarithm has a bad range, a table is read outside {
          ""}its points, or an input is missing)"
  let top (v : Array Rat) : Rat := v.foldl max 0
  -- The defects do not depend on the coordinates: when they are given (`pre`), they are reused.
  let mut dc : Nat := 0
  let mut εs : Array Rat := #[]
  match pre with
  | some (d, v) =>
    dc := d
    εs := v
  | none =>
    -- Start from the number of cuts of the previous step (`start`): neighbouring steps need
    -- about the same. Go back while the last cut did not help enough (only when `tryBack`),
    -- then on while it does.
    dc := min start maxCut
    εs ← defects dc
    let mut wentBack := false
    while tryBack && 0 < dc do
      let prev ← defects (dc - 1)
      unless cutGain * top prev ≤ top εs do break
      dc := dc - 1
      εs := prev
      wentBack := true
    while dc < maxCut && !wentBack do
      let next ← defects (dc + 1)
      unless top next < cutGain * top εs do break
      dc := dc + 1
      εs := next
  let ε := roundUp (top εs)
  let bxR := match coords with
    | none =>
      ODECheck.box n (ODEPath.lowQQ y0 ym yc y1 R) (ODEPath.highQQ y0 ym yc y1 R) ⟨a, b⟩ params
    | some (P, _) => ODEMatrix.boxMQ P params a b y0 ym yc y1 R
  for k in List.finRange n do
    for j in List.finRange n do
      if (Formula.slopeQ bxR j (fs k)).isNone then
        throw s!"step {i}: the slope of {what k} in value {j} has no range within the radius {
          ""}(narrow the radius or the step)"
  -- The rate: the largest, over the equations (can be below 0).
  let K ← match coords with
    | none =>
      let rates := (List.finRange n).map fun k => (List.ofFn fun j => ODECheck.rateQ fs bxR k j).sum
      pure (roundUp (rates.foldl max (rates.headD 0)))
    | some (P, Q) => match ODEMatrix.rateMaxQ fs P Q bxR with
      | some K => pure (roundUp K)
      | none => throw s!"step {i}: a slope has no range within the radius"
  -- With new coordinates, the defect as one length there (Pythagoras).
  let εe := match coords with
    | none => ε
    | some (_, Q) => sqrtUp ((List.ofFn fun r => ODEMatrix.defInQ Q
        (fun k => εs.getD k 0) r ^ 2).sum)
  let e := roundUp (ODECheck.gbUpQ δ K εe (b - a))
  unless e < R do
    throw s!"step {i}: the error bound grows to {showDecUp e 9}, not below the radius {
      showDec R 9} (defect {showDecUp εe 9}, rate {showDecUp K 6}); use shorter steps, {
      ""}middle states, a more accurate solver, a larger radius{
      if euclid then "" else ", or new coordinates if the system swings"}"
  return (dc, ε, εs, εe, K, e)

/-- A fraction rounded to about 9 significant digits (0 if it is not a finite number in floating
point). Used for the parts of a path the checker chooses: any value is correct, and short
fractions keep the later checks fast. -/
def short (x : Rat) : Rat :=
  let f := AutoCoord.toF x
  if f == 0 || !f.isFinite then 0 else
    let k : Int := (Float.log10 f.abs).floor.toInt64.toInt
    let d : Int := 9 - k
    let m : Int := (f * Float.pow 10 (Float.ofInt d)).round.toInt64.toInt
    if 0 ≤ d then (m : Rat) / ((10 ^ d.toNat : Nat) : Rat) else (m : Rat) * ((10 ^
        (-d).toNat : Nat) : Rat)

/-- The right-hand sides at a time and state, with every parameter at the middle of its range
(0 for an equation without a value there). Used only to choose the paths. -/
def slopesAt {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (t : Rat)
    (y : Fin n → Rat) : Array Rat :=
  let pm := params.map fun I => (⟨(I.lo + I.hi) / 2, (I.lo + I.hi) / 2⟩ : Interval Rat)
  let bx := ODECheck.box n y y ⟨t, t⟩ pm
  Array.ofFn fun k : Fin n => match Formula.encloseQ bx (fs k) with
    | some I => short ((I.lo + I.hi) / 2)
    | none => 0

/-- Read a square matrix. -/
def readMatrix (name : String) (n : Nat) (a : Array (Array RatLit)) :
    Except String (Fin n → Fin n → Rat) := do
  unless a.size = n do throw s!"{name}: expected {n} rows, got {a.size}"
  for row in a, k in [0:n] do checkVector s!"{name}[{k}]" row n
  pure fun i k => entry a i k

/-- When a step passes but its errors grow, the checker tries new coordinates, at most once
every this many steps. This only saves time: the proof does not depend on it. -/
def retryGap : Nat := 10

/-- Validate a raw `trajectory` certificate. -/
def verifyTrajectory (c : TrajectoryLit) : Except String VerifiedTrajectory := do
  unless c.kind = "trajectory" do throw s!"kind: expected \"trajectory\", got \"{c.kind}\""
  let n := c.state.size
  if n = 0 then throw "state: give at least one state value"
  unless c.equations.size = n do
    throw s!"equations: expected {n} (one per state value), got {c.equations.size}"
  let eqs ← c.equations.mapM parseFormula
  let ps := c.parameters.getD #[]
  for inp in ps, j in [0:ps.size] do
    checkVector s!"parameters[{j}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"parameter {inp.name}: lo is above hi"
  let params : Array (Interval Rat) := ps.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let N1 := c.times.size
  if N1 < 2 then throw "times: give at least two times"
  unless c.states.size = N1 do throw s!"states: expected {N1} (one per time), got {c.states.size}"
  checkVector "times" c.times N1
  for row in c.states, k in [0:N1] do checkVector s!"states[{k}]" row n
  if let some ms := c.midStates then
    unless ms.size = N1 - 1 do
      throw s!"midStates: expected {N1 - 1} (one per step), got {ms.size}"
    for row in ms, k in [0:N1 - 1] do checkVector s!"midStates[{k}]" row n
  checkVector "startError" #[c.startError, c.radius] 2
  let fs : Fin n → Formula := fun k => eqs.getD k (.const 0)
  let T : Nat → Rat := fun i => (c.times.getD i default).toRat
  let Y : Nat → Fin n → Rat := fun i k => entry c.states i k
  let N := N1 - 1
  -- The paths: the slopes `f0`, `f1` of the equations at both ends of a step of length `h` give
  -- the cubic part `h (f0 + f1) / 2 − (y1 − y0)` and, without middle states, the middle
  -- `(y0 + y1) / 2 + h (f0 − f1) / 8`. The path is then the cubic with these end slopes.
  let Sl : Array (Array Rat) := Array.ofFn fun i : Fin N1 => slopesAt fs params (T i) (Y i)
  let sl (i : Nat) (k : Fin n) : Rat := (Sl.getD i #[]).getD k 0
  let Ca : Array (Array Rat) := Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n =>
    let h := T (i + 1) - T i
    short (h * (sl i k + sl (i + 1) k) / 2 - (Y (i + 1) k - Y i k))
  let C : Nat → Fin n → Rat := fun i k => (Ca.getD i #[]).getD k 0
  let Ma : Array (Array Rat) := match c.midStates with
    | some ms => Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n => entry ms i k
    | none => Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n =>
      let h := T (i + 1) - T i
      (Y i k + Y (i + 1) k) / 2 + short (h * (sl i k - sl (i + 1) k) / 8)
  let M : Nat → Fin n → Rat := fun i k => (Ma.getD i #[]).getD k 0
  let δ := c.startError.toRat
  let R := c.radius.toRat
  unless 0 ≤ δ do throw "startError: must not be below 0"
  for i in [0:N] do
    unless T i < T (i + 1) do throw s!"times: time {i + 1} is not after time {i}"
  let lim (o : Option (Array (Option RatLit))) (name : String) :
      Except String (Fin n → Option Rat) := do
    match o with
    | none => pure fun _ => none
    | some a =>
      unless a.size = n do throw s!"{name}: expected {n} entries, got {a.size}"
      if a.any fun v => v.any (·.den == 0) then throw s!"{name}: zero denominator"
      pure fun k => (a.getD k none).map RatLit.toRat
  let low ← lim c.low "low"
  let high ← lim c.high "high"
  -- New coordinates at the start, if any (as stored matrices).
  let toMat (A : Fin n → Fin n → Rat) : AutoCoord.Mat :=
    Array.ofFn fun (a : Fin n) => Array.ofFn fun (b : Fin n) => A a b
  let mf (A : AutoCoord.Mat) : Fin n → Fin n → Rat := fun a b => AutoCoord.get A a b
  let findHere (k : Nat) : Except String (AutoCoord.Mat × AutoCoord.Mat) := do
    let (Pm, Qm) ← AutoCoord.find n fs params (T k) (Y k)
    unless decide (ODECoord.IsInvQ (mf Pm) (mf Qm)) do
      throw s!"findCoordinates: the coordinates found at step {k} are not exact inverses"
    pure (Pm, Qm)
  let canFind := c.coordinates.isNone && c.findCoordinates = some true
  let start ← match c.coordinates with
    | none => if canFind then some <$> findHere 0 else pure none
    | some cl => do
      let P ← readMatrix "coordinates.P" n cl.P
      let Q ← readMatrix "coordinates.Q" n cl.Q
      unless decide (ODECoord.IsInvQ P Q) do
        throw "coordinates: P times Q is not the identity matrix"
      pure (some (toMat P, toMat Q))
  -- The start error, as a length in the new coordinates if there are any.
  let E0 := match start with
    | none => δ
    | some (_, Qm) => ODECoord.allAbsQ (mf Qm) * δ
  -- The proof needs a start error above 0; a larger one is still true.
  let E0 := max (roundUp E0) (1 / errorScale)
  unless E0 < R do throw s!"startError: the start error {showDecUp E0 9} must be below the radius"
  -- Step by step: defect, rate, error. With new coordinates, a step that fails is tried once
  -- more with coordinates found at its start (when the checker may find them), and the error is
  -- carried over to them.
  let mut cur := start
  let mut Ps : Array AutoCoord.Mat := #[]
  let mut Qs : Array AutoCoord.Mat := #[]
  let mut changes : Nat := 0
  let mut lastTry : Nat := 0
  let mut E : Array Rat := #[E0]
  let mut F : Array Rat := #[]
  let mut Eps : Array Rat := #[]
  let mut EpsV : Array (Array Rat) := #[]
  let mut Eta : Array Rat := #[]
  let mut Ks : Array Rat := #[]
  let mut Ds : Array Nat := #[]
  for i in [0:N] do
    let pq := cur.map fun (Pm, Qm) => (mf Pm, mf Qm)
    let r := stepNumbers pq fs params c.state i (T i) (T (i + 1)) (Y i) (M i) (C i)
      (Y (i + 1)) (E.getD i 0) R (start := Ds.back?.getD 0) (tryBack := i % retryGap == 0)
    -- New coordinates found at the start of this step, with the error carried over to them
    -- (`NodeOk`) and the step's numbers in them. Computed only when wanted.
    let attempt (_ : Unit) :
        Except String
            ((Nat × Rat × Array Rat × Rat × Rat × Rat) × AutoCoord.Mat × AutoCoord.Mat × Rat) := do
      let some (Pm, _) := cur | throw "no coordinates"
      let (Pn, Qn) ← findHere i
      let f := F.getD (i - 1) 0
      -- Each state value within `rowAbs P j · f`, then Pythagoras in the new coordinates.
      let sq := (List.ofFn fun r => ODEMatrix.defInQ (mf Qn) (fun j => ODECoord.rowAbsQ
          (mf Pm) j * f) r ^ 2).sum
      -- Or through `C = Q' P`, which is better when the coordinates change only a little.
      let G := ODEMatrix.gramQ (ODEMatrix.changeQ (mf Pm) (mf Qn))
      let g := (List.finRange n).foldl (fun m r => max m (ODEMatrix.rateOfQ G G r)) 0
      let Ei := min (sqrtUp sq) (sqrtUp (g * f ^ 2))
      let pre := match r with
        | .ok (dc, _, εs, _, _, _) => some (dc, εs)
        | .error _ => none
      let v ← stepNumbers (some (mf Pn, mf Qn)) fs params c.state i (T i) (T (i + 1)) (Y i)
        (M i) (C i) (Y (i + 1)) Ei R pre
      pure (v, Pn, Qn, Ei)
    -- New coordinates are tried when the step fails or its errors grow (rate above 0).
    let wantNew := canFind && 0 < i && match r with
      | .ok (_, _, _, _, K, _) => decide (0 < K) && lastTry + retryGap ≤ i
      | .error _ => true
    let (dc, ε, εs, η, K, e) ← match r with
      | .ok v =>
        if wantNew then
          lastTry := i
          match attempt () with
          | .ok (v', Pn, Qn, Ei) =>
            -- Keep the new coordinates if the step ends with a smaller error, or if errors grow
            -- more slowly in them: changing costs a little once, a slower growth pays on every
            -- later step (this matters for systems that change within each swing).
            if v'.2.2.2.2.2 < v.2.2.2.2.2 || v'.2.2.2.2.1 < v.2.2.2.2.1 then
              E := E.set! i Ei
              cur := some (Pn, Qn)
              changes := changes + 1
              pure v'
            else pure v
          | .error _ => pure v
        else pure v
      | .error msg =>
        unless wantNew do throw msg
        match attempt () with
        | .ok (v', Pn, Qn, Ei) =>
          E := E.set! i Ei
          cur := some (Pn, Qn)
          changes := changes + 1
          pure v'
        | .error msg2 => throw s!"{msg2} (with new coordinates found at step {i})"
    if let some (Pm, Qm) := cur then
      Ps := Ps.push Pm
      Qs := Qs.push Qm
    E := E.push e
    F := F.push e
    Eps := Eps.push ε
    EpsV := EpsV.push εs
    Eta := Eta.push η
    Ks := Ks.push K
    Ds := Ds.push dc
  let Ef : Nat → Rat := fun i => E.getD i 0
  let Ff : Nat → Rat := fun i => F.getD i 0
  let Epsf : Nat → Rat := fun i => Eps.getD i 0
  let EpsVf : Nat → Fin n → Rat := fun i k => (EpsV.getD i #[]).getD k 0
  let Etaf : Nat → Rat := fun i => Eta.getD i 0
  let Ksf : Nat → Rat := fun i => Ks.getD i 0
  let Dsf : Nat → Nat := fun i => Ds.getD i 0
  let coords : Option ((Nat → Fin n → Fin n → Rat) × (Nat → Fin n → Fin n → Rat)) :=
    match start with
    | none => none
    | some _ => some (fun i => mf (Ps.getD i #[]), fun i => mf (Qs.getD i #[]))
  -- How much value `k` is widened on step `i`.
  let widen (i : Nat) (k : Fin n) : Rat := match coords with
    | none => ODECheck.stepErr Ef i
    | some (P, _) => ODECoord.rowAbsQ (P i) k * max (Ef i) (Ff i)
  let worst := (List.range N).foldl (fun m i =>
    (List.finRange n).foldl (fun m k => max m (widen i k)) m) 0
  if hN : 0 < N then
    if hok : TrajGood fs params N T Y M C Dsf δ Ef Ff Epsf Ksf EpsVf Etaf R low high coords then
      pure ⟨n, fs, params, N, hN, T, Y, M, C, Dsf, δ, Ef, Ff, Epsf, EpsVf, Etaf, Ksf, R, low, high,
        coords, changes, worst, hok⟩
    else
      -- Find the first step and value beyond a limit, for the message.
      for i in [0:N] do
        for k in List.finRange n do
          let w := widen i k
          let lo := ODEPath.lowQQ (Y i) (M i) (C i) (Y (i + 1)) w k
          let hi := ODEPath.highQQ (Y i) (M i) (C i) (Y (i + 1)) w k
          if let some l := low k then
            unless l ≤ lo do
              throw s!"{c.state.getD k ""} may go down to {showDec lo 6} on step {i} (from {
                showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), below the limit {showDec l 6}"
          if let some u := high k then
            unless hi ≤ u do
              throw s!"{c.state.getD k ""} may go up to {showDecUp hi 6} on step {i} (from {
                showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), above the limit {
                showDecUp u 6}"
      throw "internal: the step checks did not repeat (please report)"
  else throw "times: give at least two times"

/-- `verifyTrajectory` of a certificate's JSON value. -/
def verifyTrajectoryOfJson (j : Json) : Except String VerifiedTrajectory := do
  let c ← fromJson? (α := TrajectoryLit) j
  verifyTrajectory c

/-- Parse a JSON string and `verifyTrajectory` it. -/
def verifyTrajectoryJson (s : String) : Except String VerifiedTrajectory := do
  let j ← Json.parse s
  verifyTrajectoryOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTrajectory

open Englib.Run Englib.Cert

/-- Checks `trajectory` certificates. -/
def checkTrajectory : KindCheck := .json fun j => do
  let V ← verifyTrajectoryOfJson j
  pure ("trajectory-within-limits",
    s!"  (every true solution stays within {showDecUp V.worst 9} of the path in every value{
      if V.coords.isSome then " (errors measured in the new coordinates" ++
        (if V.changes = 0 then ")" else s!", found again {V.changes} times along the way)")
      else ""}, from {
      showDec (V.T 0) 6} to {showDecUp (V.T V.N) 6}, and within the limits; ",
    ["the equations are the right model",
      "the true start is within startError of the first state",
      "the parameter ranges cover the real values"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "trajectory", check := checkTrajectory }]

end Englib.Cert.Kinds.CoreTrajectory
