/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.ODE.Matrix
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

open Englib.Run Set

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
def errorScale : ℕ := 10 ^ 12

/-- `q` rounded up to a whole multiple of `1 / errorScale`. -/
def roundUp (q : ℚ) : ℚ := (-(-(q * (errorScale : ℚ))).floor : ℚ) / (errorScale : ℚ)

/-- A number at least `√s`, for `s ≥ 0`: a floating-point guess, rounded up and checked; if the
check fails, `(s + 1) / 2`, which is always at least `√s`. -/
def sqrtUp (s : ℚ) : ℚ :=
  let c := (AutoCoord.toF s).sqrt
  let q : ℚ := ((c * Float.ofNat errorScale).ceil.toUInt64.toNat + 2 : ℚ) / errorScale
  if s ≤ q * q then q else (s + 1) / 2

lemma le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  have h : (0 : ℚ) < errorScale := by unfold errorScale; positivity
  rw [le_div_iff₀ h]
  have := Int.floor_le (-(q * (errorScale : ℚ)))
  have e : (-(q * (errorScale : ℚ))).floor = ⌊-(q * (errorScale : ℚ))⌋ := rfl
  rw [e]
  linarith

/-- What a verified certificate proves, in one of two modes: without new coordinates, errors are
measured by their largest value (`Englib.Core.ODE.Check`); with new coordinates `P`, `Q`, errors are
measured as one length in those coordinates, with slope tables (`Englib.Core.ODE.Matrix`). -/
def TrajGood {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E F Eps Ks : ℕ → ℚ) (EpsV : ℕ → Fin n → ℚ)
    (Eta : ℕ → ℚ) (R : ℚ) (low high : Fin n → Option ℚ) :
    Option ((ℕ → Fin n → Fin n → ℚ) × (ℕ → Fin n → Fin n → ℚ)) → Prop
  | none => ODEPath.TrajOkQ fs params N T Y M C Dp δ E Eps Ks R ∧
      ODEPath.LimitsOkQ (fun _ => 1) N Y M C E low high
  | some (P, Q) => ODEMatrix.TrajOkM fs P Q params N T Y M C Dp δ E F EpsV Eta Ks R ∧
      ODEMatrix.LimitsOkM P N Y M C E F low high

instance {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E F Eps Ks : ℕ → ℚ) (EpsV : ℕ → Fin n → ℚ)
    (Eta : ℕ → ℚ) (R : ℚ) (low high : Fin n → Option ℚ)
    (c : Option ((ℕ → Fin n → Fin n → ℚ) × (ℕ → Fin n → Fin n → ℚ))) :
    Decidable (TrajGood fs params N T Y M C Dp δ E F Eps Ks EpsV Eta R low high c) := by
  cases c with
  | none => unfold TrajGood; infer_instance
  | some PQ => unfold TrajGood; infer_instance

/-- A verified trajectory certificate. -/
structure VerifiedTrajectory where
  /-- Number of state values. -/
  n : ℕ
  /-- The right-hand sides. -/
  fs : Fin n → Formula
  /-- Parameter ranges. -/
  params : Array (Interval ℚ)
  /-- Number of steps. -/
  N : ℕ
  /-- There is at least one step. -/
  hN : 0 < N
  /-- Times. -/
  T : ℕ → ℚ
  /-- States. -/
  Y : ℕ → Fin n → ℚ
  /-- Middle states of the steps. -/
  M : ℕ → Fin n → ℚ
  /-- Cubic part of the path of each step. -/
  C : ℕ → Fin n → ℚ
  /-- How many times each step's defect check is cut in half. -/
  Dp : ℕ → ℕ
  /-- Start error, in every state value. -/
  δ : ℚ
  /-- Proved error at the start of each step (largest value, or length in the step's new
  coordinates). -/
  E : ℕ → ℚ
  /-- Proved error at the end of each step, in the step's coordinates (used with new
  coordinates). -/
  F : ℕ → ℚ
  /-- Defect on each step. -/
  Eps : ℕ → ℚ
  /-- Defect of each equation on each step (used with new coordinates). -/
  EpsV : ℕ → Fin n → ℚ
  /-- Defect on each step as a length in the new coordinates (used with new coordinates). -/
  Eta : ℕ → ℚ
  /-- Rate on each step (below 0 when the system damps errors). -/
  Ks : ℕ → ℚ
  /-- Tube size. -/
  R : ℚ
  /-- Lowest values allowed. -/
  low : Fin n → Option ℚ
  /-- Highest values allowed. -/
  high : Fin n → Option ℚ
  /-- New coordinates of each step, if any. -/
  coords : Option ((ℕ → Fin n → Fin n → ℚ) × (ℕ → Fin n → Fin n → ℚ))
  /-- How many times the checker found new coordinates along the way, for messages. -/
  changes : ℕ
  /-- Largest error of a state value, for messages. -/
  worst : ℚ
  /-- **Proof**: every step passes its checks, and the widened path stays within the limits. -/
  ok : TrajGood fs params N T Y M C Dp δ E F Eps Ks EpsV Eta R low high coords

/-- **Every true solution stays within the limits at every time from the first to the last**, for
parameters in their ranges and a true start within `δ` of the first state in every value. -/
theorem VerifiedTrajectory.holds (V : VerifiedTrajectory) {p : ℕ → ℝ}
    (hp : ODECheck.ParamsIn V.params p) {x : ℝ → Fin V.n → ℝ}
    (hc : ContinuousOn x (Icc (V.T 0 : ℝ) (V.T V.N)))
    (hx : ∀ t ∈ Ico (V.T 0 : ℝ) (V.T V.N),
      HasDerivWithinAt x (ODECheck.field V.fs p t (x t)) (Ici t) t)
    (h0 : ‖x (V.T 0) - ODECheck.toRv (V.Y 0)‖ ≤ V.δ) {t : ℝ}
    (ht : t ∈ Icc (V.T 0 : ℝ) (V.T V.N)) (j : Fin V.n) :
    (∀ l ∈ V.low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ V.high j, x t j ≤ u) := by
  have hok := V.ok
  revert hok
  cases V.coords with
  | none =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEPath.within_limitsQ V.hN h1 h2 hp hc hx h0 ht j
  | some PQ =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEMatrix.within_limitsM V.hN h1 h2 hp hc hx h0 ht j

/-- The checker cuts a step's defect check in half at most this many times (16 pieces). Only
speed depends on it: the proof holds for any number of cuts. -/
def maxCut : ℕ := 4

/-- The checker cuts once more only while the defect falls below this share of the last one. Only
speed depends on it. -/
def cutGain : ℚ := 3 / 4

/-- The defect bound of `f` on `[a, b]` cut in half `d` times, as `ODEPath.DefectCut` checks it:
the largest, over the pieces, of the miss at the middle plus its slope in time times half the
piece (`none` if a range is missing). -/
def cutBound (f : Formula) (n : ℕ) (params : Array (Interval ℚ)) : ℕ → ℚ → ℚ → Option ℚ
  | 0, a, b =>
    match Formula.enclose (ODEPath.tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
        Formula.slope (ODEPath.tbox n ⟨a, b⟩ params) n f with
    | some J, some S => some (ODECheck.absHi (some J) + ODECheck.absHi (some S) * ((b - a) / 2))
    | _, _ => none
  | d + 1, a, b => do
    let x ← cutBound f n params d a ((a + b) / 2)
    let y ← cutBound f n params d ((a + b) / 2) b
    pure (max x y)

/-- The defect, rate and end error of one step on the path through `y0`, `ym`, `y1` (computed,
then proved by `ODEPath.StepOkQ` or, with new coordinates `P`, `Q`, by `ODEMatrix.StepOkM`). -/
def stepNumbers {n : ℕ} (coords : Option ((Fin n → Fin n → ℚ) × (Fin n → Fin n → ℚ)))
    (fs : Fin n → Formula) (params : Array (Interval ℚ))
    (names : Array String) (i : ℕ) (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (δ R : ℚ)
    (pre : Option (ℕ × Array ℚ) := none) (start : ℕ := 0) (tryBack : Bool := true) :
    Except String (ℕ × ℚ × Array ℚ × ℚ × ℚ × ℚ) := do
  let euclid := coords.isSome
  let what (k : Fin n) : String := s!"equation {names.getD k ""}"
  -- The defect: on each piece, the miss at the middle plus its slope in time times half the
  -- piece. The step is cut in half while this helps enough.
  let defects (d : ℕ) : Except String (Array ℚ) :=
    (List.finRange n).toArray.mapM fun k =>
      match cutBound (ODEPath.defF fs a b y0 ym yc y1 k) n params d a b with
      | some εk => pure (roundUp εk)
      | none => throw s!"step {i}: {what k} has no range along the path (a divisor range {
          ""}contains 0, a square root or a logarithm has a bad range, a table is read outside {
          ""}its points, or an input is missing)"
  let top (v : Array ℚ) : ℚ := v.foldl max 0
  -- The defects do not depend on the coordinates: when they are given (`pre`), they are reused.
  let mut dc : ℕ := 0
  let mut εs : Array ℚ := #[]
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
      ODECheck.box n (ODEPath.lowQ y0 ym yc y1 R) (ODEPath.highQ y0 ym yc y1 R) ⟨a, b⟩ params
    | some (P, _) => ODEMatrix.boxM P params a b y0 ym yc y1 R
  for k in List.finRange n do
    for j in List.finRange n do
      if (Formula.slope bxR j (fs k)).isNone then
        throw s!"step {i}: the slope of {what k} in value {j} has no range within the radius {
          ""}(narrow the radius or the step)"
  -- The rate: the largest, over the equations (can be below 0).
  let K ← match coords with
    | none =>
      let rates := (List.finRange n).map fun k => ∑ j, ODECheck.rate fs bxR k j
      pure (roundUp (rates.foldl max (rates.headD 0)))
    | some (P, Q) => match ODEMatrix.rateMax fs P Q bxR with
      | some K => pure (roundUp K)
      | none => throw s!"step {i}: a slope has no range within the radius"
  -- With new coordinates, the defect as one length there (Pythagoras).
  let εe := match coords with
    | none => ε
    | some (_, Q) => sqrtUp (∑ r, ODEMatrix.defIn Q (fun k => εs.getD k 0) r ^ 2)
  let e := roundUp (ODECheck.gbUp δ K εe (b - a))
  unless e < R do
    throw s!"step {i}: the error bound grows to {showDecUp e 9}, not below the radius {
      showDec R 9} (defect {showDecUp εe 9}, rate {showDecUp K 6}); use shorter steps, {
      ""}middle states, a more accurate solver, a larger radius{
      if euclid then "" else ", or new coordinates if the system swings"}"
  return (dc, ε, εs, εe, K, e)

/-- A fraction rounded to about 9 significant digits (0 if it is not a finite number in floating
point). Used for the parts of a path the checker chooses: any value is correct, and short
fractions keep the later checks fast. -/
def short (x : ℚ) : ℚ :=
  let f := AutoCoord.toF x
  if f == 0 || !f.isFinite then 0 else
    let k : Int := (Float.log10 f.abs).floor.toInt64.toInt
    let d : Int := 9 - k
    let m : Int := (f * Float.pow 10 (Float.ofInt d)).round.toInt64.toInt
    if 0 ≤ d then (m : ℚ) / ((10 ^ d.toNat : ℕ) : ℚ) else (m : ℚ) * ((10 ^ (-d).toNat : ℕ) : ℚ)

/-- The right-hand sides at a time and state, with every parameter at the middle of its range
(0 for an equation without a value there). Used only to choose the paths. -/
def slopesAt {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (t : ℚ)
    (y : Fin n → ℚ) : Array ℚ :=
  let pm := params.map fun I => (⟨(I.lo + I.hi) / 2, (I.lo + I.hi) / 2⟩ : Interval ℚ)
  let bx := ODECheck.box n y y ⟨t, t⟩ pm
  Array.ofFn fun k : Fin n => match Formula.enclose bx (fs k) with
    | some I => short ((I.lo + I.hi) / 2)
    | none => 0

/-- Read a square matrix. -/
def readMatrix (name : String) (n : ℕ) (a : Array (Array RatLit)) :
    Except String (Fin n → Fin n → ℚ) := do
  unless a.size = n do throw s!"{name}: expected {n} rows, got {a.size}"
  for row in a, k in [0:n] do checkVector s!"{name}[{k}]" row n
  pure fun i k => entry a i k

/-- When a step passes but its errors grow, the checker tries new coordinates, at most once
every this many steps. This only saves time: the proof does not depend on it. -/
def retryGap : ℕ := 10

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
  let params : Array (Interval ℚ) := ps.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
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
  let T : ℕ → ℚ := fun i => (c.times.getD i default).toRat
  let Y : ℕ → Fin n → ℚ := fun i k => entry c.states i k
  let N := N1 - 1
  -- The paths: the slopes `f0`, `f1` of the equations at both ends of a step of length `h` give
  -- the cubic part `h (f0 + f1) / 2 − (y1 − y0)` and, without middle states, the middle
  -- `(y0 + y1) / 2 + h (f0 − f1) / 8`. The path is then the cubic with these end slopes.
  let Sl : Array (Array ℚ) := Array.ofFn fun i : Fin N1 => slopesAt fs params (T i) (Y i)
  let sl (i : ℕ) (k : Fin n) : ℚ := (Sl.getD i #[]).getD k 0
  let Ca : Array (Array ℚ) := Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n =>
    let h := T (i + 1) - T i
    short (h * (sl i k + sl (i + 1) k) / 2 - (Y (i + 1) k - Y i k))
  let C : ℕ → Fin n → ℚ := fun i k => (Ca.getD i #[]).getD k 0
  let Ma : Array (Array ℚ) := match c.midStates with
    | some ms => Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n => entry ms i k
    | none => Array.ofFn fun i : Fin N => Array.ofFn fun k : Fin n =>
      let h := T (i + 1) - T i
      (Y i k + Y (i + 1) k) / 2 + short (h * (sl i k - sl (i + 1) k) / 8)
  let M : ℕ → Fin n → ℚ := fun i k => (Ma.getD i #[]).getD k 0
  let δ := c.startError.toRat
  let R := c.radius.toRat
  unless 0 ≤ δ do throw "startError: must not be below 0"
  for i in [0:N] do
    unless T i < T (i + 1) do throw s!"times: time {i + 1} is not after time {i}"
  let lim (o : Option (Array (Option RatLit))) (name : String) :
      Except String (Fin n → Option ℚ) := do
    match o with
    | none => pure fun _ => none
    | some a =>
      unless a.size = n do throw s!"{name}: expected {n} entries, got {a.size}"
      if a.any fun v => v.any (·.den == 0) then throw s!"{name}: zero denominator"
      pure fun k => (a.getD k none).map RatLit.toRat
  let low ← lim c.low "low"
  let high ← lim c.high "high"
  -- New coordinates at the start, if any (as stored matrices).
  let toMat (A : Fin n → Fin n → ℚ) : AutoCoord.Mat :=
    Array.ofFn fun (a : Fin n) => Array.ofFn fun (b : Fin n) => A a b
  let mf (A : AutoCoord.Mat) : Fin n → Fin n → ℚ := fun a b => AutoCoord.get A a b
  let findHere (k : ℕ) : Except String (AutoCoord.Mat × AutoCoord.Mat) := do
    let (Pm, Qm) ← AutoCoord.find n fs params (T k) (Y k)
    unless decide (ODECoord.IsInv (mf Pm) (mf Qm)) do
      throw s!"findCoordinates: the coordinates found at step {k} are not exact inverses"
    pure (Pm, Qm)
  let canFind := c.coordinates.isNone && c.findCoordinates = some true
  let start ← match c.coordinates with
    | none => if canFind then some <$> findHere 0 else pure none
    | some cl => do
      let P ← readMatrix "coordinates.P" n cl.P
      let Q ← readMatrix "coordinates.Q" n cl.Q
      unless decide (ODECoord.IsInv P Q) do
        throw "coordinates: P times Q is not the identity matrix"
      pure (some (toMat P, toMat Q))
  -- The start error, as a length in the new coordinates if there are any.
  let E0 := match start with
    | none => δ
    | some (_, Qm) => ODECoord.allAbs (mf Qm) * δ
  -- The proof needs a start error above 0; a larger one is still true.
  let E0 := max (roundUp E0) (1 / errorScale)
  unless E0 < R do throw s!"startError: the start error {showDecUp E0 9} must be below the radius"
  -- Step by step: defect, rate, error. With new coordinates, a step that fails is tried once
  -- more with coordinates found at its start (when the checker may find them), and the error is
  -- carried over to them.
  let mut cur := start
  let mut Ps : Array AutoCoord.Mat := #[]
  let mut Qs : Array AutoCoord.Mat := #[]
  let mut changes : ℕ := 0
  let mut lastTry : ℕ := 0
  let mut E : Array ℚ := #[E0]
  let mut F : Array ℚ := #[]
  let mut Eps : Array ℚ := #[]
  let mut EpsV : Array (Array ℚ) := #[]
  let mut Eta : Array ℚ := #[]
  let mut Ks : Array ℚ := #[]
  let mut Ds : Array ℕ := #[]
  for i in [0:N] do
    let pq := cur.map fun (Pm, Qm) => (mf Pm, mf Qm)
    let r := stepNumbers pq fs params c.state i (T i) (T (i + 1)) (Y i) (M i) (C i)
      (Y (i + 1)) (E.getD i 0) R (start := Ds.back?.getD 0) (tryBack := i % retryGap == 0)
    -- New coordinates found at the start of this step, with the error carried over to them
    -- (`NodeOk`) and the step's numbers in them. Computed only when wanted.
    let attempt (_ : Unit) :
        Except String ((ℕ × ℚ × Array ℚ × ℚ × ℚ × ℚ) × AutoCoord.Mat × AutoCoord.Mat × ℚ) := do
      let some (Pm, _) := cur | throw "no coordinates"
      let (Pn, Qn) ← findHere i
      let f := F.getD (i - 1) 0
      -- Each state value within `rowAbs P j · f`, then Pythagoras in the new coordinates.
      let sq := ∑ r, ODEMatrix.defIn (mf Qn) (fun j => ODECoord.rowAbs (mf Pm) j * f) r ^ 2
      -- Or through `C = Q' P`, which is better when the coordinates change only a little.
      let G := ODEMatrix.gram (ODEMatrix.change (mf Pm) (mf Qn))
      let g := (List.finRange n).foldl (fun m r => max m (ODEMatrix.rateOf G G r)) 0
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
  let Ef : ℕ → ℚ := fun i => E.getD i 0
  let Ff : ℕ → ℚ := fun i => F.getD i 0
  let Epsf : ℕ → ℚ := fun i => Eps.getD i 0
  let EpsVf : ℕ → Fin n → ℚ := fun i k => (EpsV.getD i #[]).getD k 0
  let Etaf : ℕ → ℚ := fun i => Eta.getD i 0
  let Ksf : ℕ → ℚ := fun i => Ks.getD i 0
  let Dsf : ℕ → ℕ := fun i => Ds.getD i 0
  let coords : Option ((ℕ → Fin n → Fin n → ℚ) × (ℕ → Fin n → Fin n → ℚ)) := match start with
    | none => none
    | some _ => some (fun i => mf (Ps.getD i #[]), fun i => mf (Qs.getD i #[]))
  -- How much value `k` is widened on step `i`.
  let widen (i : ℕ) (k : Fin n) : ℚ := match coords with
    | none => ODECheck.stepErr Ef i
    | some (P, _) => ODECoord.rowAbs (P i) k * max (Ef i) (Ff i)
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
          let lo := ODEPath.lowQ (Y i) (M i) (C i) (Y (i + 1)) w k
          let hi := ODEPath.highQ (Y i) (M i) (C i) (Y (i + 1)) w k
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

/-- Parse a JSON string and `verifyTrajectory` it. -/
def verifyTrajectoryJson (s : String) : Except String VerifiedTrajectory := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrajectoryLit) j
  verifyTrajectory c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTrajectory

open Englib.Run Englib.Cert

/-- Checks `trajectory` certificates. -/
def checkTrajectory : KindCheck := .simple fun contents => do
  let V ← verifyTrajectoryJson contents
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
