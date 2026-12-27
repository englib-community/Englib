/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Rotor.CriticalSpeed.Defs
public import Englib.Cert.Core.Modes.Frequencies
public import Englib.Cert.Mechanical.Vibration.Response

/-!
# Certificates: critical speeds of a rotor, all of them or none in a range

```json
{ "kind": "critical-speeds",
  "planes": "same",
  "M": [[...]], "G": [[...]], "K": [[...]],
  "uncertain": [ {"name": "bearing", "lo": 0.9, "hi": 1.1, "K": [[...]]} ],
  "unit": "rpm",
  "claims": [ {"whirl": "forward", "clear": [2000, 3000]},
              {"whirl": "forward", "critical": [[1400, 1500], [5200, 5300]], "upTo": 6000} ] }
```

The rotor turns at the speed `Ω`. With `"planes": "same"`, the supports are the same in both planes;
`M`, `G` and `K` are symmetric matrices of one plane, and the forward and the backward whirl are
told apart. With `"planes": "different"`, `M`, `K` (symmetric) and `G` (skew) are the matrices of
all coordinates, in `M q̈ + Ω G q̇ + K q = 0`, and `whirl` is `"any"`.

A speed is critical when a free whirl has the frequency `s Ω`, with `s` the field `multiple` (1 when
left out). A claim says either that a range of speeds holds no critical speed (`clear`), or that the
critical speeds up to `upTo` all lie in the given ranges, with at least one in each (`critical`).

The checker counts the negative pivots of `K − Ω² N` at the ends of each range, with exact
fractions. No whirl frequency is computed, and no speed is sampled.

## Main definitions

* `Cert.CriticalSpeedsLit`, `Cert.VerifiedCriticalSpeeds`, `Cert.verifyCriticalSpeedsJson`.

## Main statements

* `Cert.VerifiedCriticalSpeeds.clear` (in `Meaning`): **no speed of the range is critical**.
* `Cert.VerifiedCriticalSpeeds.none_missed`, `Cert.VerifiedCriticalSpeeds.each_holds_one` (in
  `Meaning`): **every critical speed up to `upTo` lies in one of the ranges, and each range holds
  one**.

## Tags

certificate, JSON, rotor, critical speed, whirl, Campbell diagram, gyroscopic
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One claim about the critical speeds. -/
structure SpeedClaimLit where
  /-- `"forward"`, `"backward"` or `"any"`. -/
  whirl : String
  /-- A range of speeds that must hold no critical speed. -/
  clear : Option (Array RatLit) := none
  /-- Ranges, in order, that hold all the critical speeds up to `upTo`, at least one in each. -/
  critical : Option (Array (Array RatLit)) := none
  /-- The highest speed of the claim `critical`. -/
  upTo : Option RatLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure CriticalSpeedsLit where
  /-- Must be `"critical-speeds"`. -/
  kind : String
  /-- `"same"` or `"different"`. -/
  planes : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Gyroscopic matrix: symmetric for `"same"`, skew for `"different"`. -/
  G : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Uncertain stiffnesses. -/
  uncertain : Option (Array UncertainPartLit) := none
  /-- `"rad/s"`, `"Hz"` or `"rpm"`: the unit of the speeds. -/
  unit : String
  /-- A speed `Ω` is critical when a whirl has the frequency `multiple · Ω`. -/
  multiple : Option RatLit := none
  /-- The claims. -/
  claims : Array SpeedClaimLit
  deriving FromJson, ToJson

/-- What a claim says, once read. -/
inductive SpeedClaim where
  /-- No critical speed from `lo` to `hi`. -/
  | clear (lo hi : Rat)
  /-- All the critical speeds up to `top` lie in these ranges, at least one in each. -/
  | all (ranges : List (Rat × Rat)) (top : Rat)

/-- Two matrices that bound the stiffness from below and from above, and the matrix that weakens it
as the square of the speed grows. -/
structure SpeedPencil where
  /-- Size. -/
  m : Nat
  /-- Lowest stiffness. -/
  K₁ : Fin m → Fin m → Rat
  /-- Highest stiffness. -/
  K₂ : Fin m → Fin m → Rat
  /-- The weakening matrix. -/
  N : Fin m → Fin m → Rat

/-- A matrix with each entry stored. -/
def stored {m : Nat} (A : Fin m → Fin m → Rat) : { B : Fin m → Fin m → Rat // B = MatQ.memo A } :=
  let B := MatQ.memo A
  ⟨B, rfl⟩

/-- Binary places of the speeds in rad/s, which are rounded outward. -/
def speedPlaces : Nat := 20

/-- The square of `x` rounded down to `speedPlaces` binary places. -/
def sqDown (x : Rat) : Rat := ((x * 2 ^ speedPlaces).floor / 2 ^ speedPlaces) ^ 2

/-- The square of `x` rounded up to `speedPlaces` binary places. -/
def sqUp (x : Rat) : Rat := (-(-(x * 2 ^ speedPlaces)).floor / 2 ^ speedPlaces) ^ 2

namespace SpeedPencil

variable (P : SpeedPencil)

/-- No critical speed from `lo` to `hi`: `K₁ − Ω² N` at `hi` has no more negative pivots than
`K₂ − Ω² N` at `lo` (none at all when `lo` is 0). -/
def clearOk (u : FreqUnit) (lo hi : Rat) : Bool :=
  decide (0 ≤ lo ∧ lo ≤ hi ∧ 0 < hi) &&
    (match negCount (shiftMat P.K₁ P.N (sqUp (u.factorHi * hi))) with
    | none => false
    | some b =>
      b == 0 ||
        (decide (0 < sqDown (u.factorLo * lo)) &&
          match negCount (shiftMat P.K₂ P.N (sqDown (u.factorLo * lo))) with
          | none => false
          | some a => decide (b ≤ a)))

/-- A critical speed between `lo` and `hi`: `K₂ − Ω² N` at `hi` has more negative pivots than
`K₁ − Ω² N` at `lo`. -/
def holdsOk (u : FreqUnit) (lo hi : Rat) : Bool :=
  decide (0 < lo ∧ lo < hi) && decide (0 < sqDown (u.factorLo * hi)) &&
    (match negCount (shiftMat P.K₁ P.N (sqUp (u.factorHi * lo))),
        negCount (shiftMat P.K₂ P.N (sqDown (u.factorLo * hi))) with
    | some a, some b => decide (a < b)
    | _, _ => false)

/-- The ranges, in order, each hold a critical speed, and the speeds outside them up to `top` hold
none. -/
def allOk (u : FreqUnit) (start : Rat) : List (Rat × Rat) → Rat → Bool
  | [], top => P.clearOk u start top
  | (a, b) :: rest, top => P.clearOk u start a && P.holdsOk u a b && allOk u b rest top

/-- The check of one claim. -/
def claimOk (u : FreqUnit) : SpeedClaim → Bool
  | .clear lo hi => P.clearOk u lo hi
  | .all ranges top => P.allOk u 0 ranges top

/-- The lowest and the highest stiffness allowed, for the message of a refusal. -/
def countAt (highest : Bool) (om : Rat) : Option Nat :=
  negCount (shiftMat (if highest then P.K₂ else P.K₁) P.N (sqDown om))

/-- Halvings of `locate`. -/
def locateSteps : Nat := 24

/-- A critical speed (rad/s) between `lo` and `hi`, for the lowest or the highest stiffness: where
the number of negative pivots grows (for a message only). -/
def locate (highest : Bool) (lo hi : Rat) : Option Rat := Id.run do
  let some a := if lo = 0 then some 0 else P.countAt highest lo | return none
  let some b := P.countAt highest hi | return none
  if b ≤ a then return none
  let mut l := lo
  let mut h := hi
  for _ in [0:locateSteps] do
    let c := (l + h) / 2
    match P.countAt highest c with
    | some k => if a < k then h := c else l := c
    | none => return some c
  return some h

end SpeedPencil

/-- A rotor, with ranges for the stiffness of its supports. -/
structure RotorQ where
  /-- Number of coordinates. -/
  n : Nat
  /-- Mass. -/
  M : Fin n → Fin n → Rat
  /-- Gyroscopic matrix, for the speed 1 rad/s. -/
  G : Fin n → Fin n → Rat
  /-- Stiffness when every uncertain value is 0. -/
  K : Fin n → Fin n → Rat
  /-- What one unit of each uncertain value adds to the stiffness. -/
  As : List (Fin n → Fin n → Rat)
  /-- The ranges of the uncertain values. -/
  ps : List (Interval Rat)
  /-- The multiple `s` of the speed. -/
  s : Rat

/-- The pair of matrices of a direction of whirl. -/
def RotorQ.pencil (R : RotorQ) (w : Rotor.Whirl) : SpeedPencil :=
  let K₁ := stored (Rotor.stiffQ R.K R.As (R.ps.map (·.lo)))
  let K₂ := stored (Rotor.stiffQ R.K R.As (R.ps.map (·.hi)))
  match w with
  | .forward => ⟨R.n, K₁.1, K₂.1, Rotor.sameN R.M R.G R.s true⟩
  | .backward => ⟨R.n, K₁.1, K₂.1, Rotor.sameN R.M R.G R.s false⟩
  | .any => ⟨R.n + R.n, Rotor.twice K₁.1, Rotor.twice K₂.1, Rotor.anyN R.M R.G R.s⟩

/-- `Aᵀ = −A`. -/
def skewOk {n : Nat} (A : Fin n → Fin n → Rat) : Bool :=
  decide (MatQ.Same (MatQ.transpose A) (MatQ.neg A))

/-- Possible matrices: a symmetric positive definite mass and lowest stiffness, a gyroscopic matrix
that is symmetric (`same`) or skew, uncertain values that add stiffness, a multiple above 0. -/
def RotorQ.ok (R : RotorQ) (same : Bool) : Bool :=
  symOk R.M && ldlOk R.M && (if same then symOk R.G else skewOk R.G) && symOk R.K &&
    (R.As.all fun A => symOk A && psdOk A) &&
    ldlOk (stored (Rotor.stiffQ R.K R.As (R.ps.map (·.lo)))).1 &&
    decide (0 < R.s) && decide (R.As.length = R.ps.length) &&
    R.ps.all (fun I => decide (I.lo ≤ I.hi))

/-- A verified certificate. -/
structure VerifiedCriticalSpeeds where
  /-- The rotor. -/
  R : RotorQ
  /-- The supports are the same in both planes. -/
  same : Bool
  /-- The unit of the speeds. -/
  unit : FreqUnit
  /-- The claims. -/
  claims : List (Rotor.Whirl × SpeedClaim)
  /-- **Proof**: the matrices are possible ones. -/
  hR : R.ok same = true
  /-- **Proof**: there is a coordinate and a claim. -/
  hSome : 0 < R.n ∧ claims ≠ []
  /-- **Proof**: every claim passes, and speaks of the right kind of whirl. -/
  hC : ∀ c ∈ claims, (same = true ↔ c.1 ≠ .any) ∧ (R.pencil c.1).claimOk unit c.2 = true

/-- The name of a direction, for a message. -/
def whirlName : Rotor.Whirl → String
  | .forward => "forward critical speed"
  | .backward => "backward critical speed"
  | .any => "critical speed"

/-- Read a direction. -/
def whirlOf? : String → Option Rotor.Whirl
  | "forward" => some .forward
  | "backward" => some .backward
  | "any" => some .any
  | _ => none

/-- Why a range is not clear. -/
def notClear (P : SpeedPencil) (u : FreqUnit) (w : Rotor.Whirl) (uncertain : Bool) (lo hi : Rat) :
    String :=
  let a := u.factorLo * lo
  let b := u.factorHi * hi
  let where_ := s!"{showDec lo 6} and {showDecUp hi 6} {u.name}"
  match P.locate false a b, P.locate true a b with
  | some x, _ => s!"a {whirlName w} lies near {u.show x}, between {where_}\
      {if uncertain then " (with every uncertain value at its lowest)" else ""}"
  | none, some x => s!"a {whirlName w} lies near {u.show x}, between {where_} (with every \
      uncertain value at its highest)"
  | none, none =>
    if uncertain then s!"a {whirlName w} crosses the range between {where_} for some of the \
      uncertain values"
    else s!"a {whirlName w} lies at an end of the range between {where_}: move that end a little"

/-- Explain the first failure of `allOk`. -/
def explainAll (P : SpeedPencil) (u : FreqUnit) (w : Rotor.Whirl) (uncertain : Bool) (start : Rat) :
    List (Rat × Rat) → Rat → String
  | [], top => s!"outside the ranges given, {notClear P u w uncertain start top}"
  | (a, b) :: rest, top =>
    if !(decide (0 ≤ start ∧ start ≤ a ∧ a < b ∧ 0 < a)) then
      s!"critical: the ranges must be in order, above 0, each with low < high"
    else if !P.clearOk u start a then
      s!"outside the ranges given, {notClear P u w uncertain start a}"
    else if !P.holdsOk u a b then
      s!"no {whirlName w} is shown to lie between {showDec a 6} and {showDecUp b 6} {u.name}\
        {if uncertain then " for every value of the uncertain parts: widen the range" else ""}"
    else explainAll P u w uncertain b rest top

/-- Validate a raw `critical-speeds` certificate. -/
def verifyCriticalSpeeds (c : CriticalSpeedsLit) : Except String VerifiedCriticalSpeeds := do
  unless c.kind = "critical-speeds" do
    throw s!"kind: expected \"critical-speeds\", got \"{c.kind}\""
  let same ← match c.planes with
    | "same" => pure true
    | "different" => pure false
    | x => throw s!"planes: expected \"same\" or \"different\", got \"{x}\""
  let n := c.M.size
  if n = 0 then throw "M: empty matrix"
  let M ← optMatrix "M" n c.M
  let G ← optMatrix "G" n c.G
  let K ← optMatrix "K" n c.K
  let us := c.uncertain.getD #[]
  checkNames "uncertain" (us.toList.map (·.name))
  let mut As : List (Fin n → Fin n → Rat) := []
  let mut ps : List (Interval Rat) := []
  for u in us do
    checkVector s!"uncertain value {u.name}" #[u.lo, u.hi] 2
    unless decide (u.lo.toRat ≤ u.hi.toRat) do
      throw s!"uncertain value {u.name}: lo is above hi"
    if u.M.isSome || u.C.isSome || u.K.isNone then
      throw s!"uncertain value {u.name}: only a stiffness K can be uncertain here"
    let A ← optMatrix s!"{u.name}: K" n u.K
    unless symOk A && psdOk A do
      throw s!"uncertain value {u.name}: K must be symmetric and positive semidefinite (a larger \
        value makes the support stiffer)"
    As := As ++ [A]
    ps := ps ++ [⟨u.lo.toRat, u.hi.toRat⟩]
  let some unit := FreqUnit.ofString? c.unit
    | throw s!"unit: expected \"rad/s\", \"Hz\" or \"rpm\", got \"{c.unit}\""
  checkVector "multiple" #[c.multiple.getD ⟨1, 1⟩] 1
  let s := (c.multiple.getD ⟨1, 1⟩).toRat
  unless decide (0 < s) do throw "multiple: must be above 0"
  unless symOk M do throw "M is not symmetric"
  unless ldlOk M do throw "M is not positive definite (every mass matrix must be)"
  unless symOk K do throw "K is not symmetric"
  if same then
    unless symOk G do throw "G is not symmetric (it must be, for the matrices of one plane)"
  else
    unless skewOk G do throw "G is not skew (Gᵀ = −G), as a gyroscopic matrix must be"
  let R : RotorQ := ⟨n, M, G, K, As, ps, s⟩
  unless ldlOk (stored (Rotor.stiffQ K As (ps.map (·.lo)))).1 do
    throw s!"K is not positive definite{if ps.isEmpty then "" else
      " with every uncertain value at its lowest"}: the rotor is not held by its supports"
  if c.claims.isEmpty then throw "claims: give at least one claim"
  let mut claims : List (Rotor.Whirl × SpeedClaim) := []
  for x in c.claims, i in [0:c.claims.size] do
    let some w := whirlOf? x.whirl
      | throw s!"claims[{i}].whirl: expected \"forward\", \"backward\" or \"any\""
    if same && w == .any then
      throw s!"claims[{i}].whirl: with the same supports in both planes, say \"forward\" or \
        \"backward\""
    if !same && w != .any then
      throw s!"claims[{i}].whirl: with different planes, a whirl is neither forward nor backward: \
        say \"any\""
    let P := R.pencil w
    match x.clear, x.critical, x.upTo with
    | some r, none, none => do
      checkVector s!"claims[{i}].clear" r 2
      let lo := vecEntry r 0
      let hi := vecEntry r 1
      unless decide (0 ≤ lo ∧ lo ≤ hi ∧ 0 < hi) do
        throw s!"claims[{i}].clear: need 0 ≤ low ≤ high, and high above 0"
      unless P.clearOk unit lo hi do throw (notClear P unit w (!ps.isEmpty) lo hi)
      claims := claims ++ [(w, .clear lo hi)]
    | none, some rs, some top => do
      checkVector s!"claims[{i}].upTo" #[top] 1
      let mut ranges : List (Rat × Rat) := []
      for r in rs do
        checkVector s!"claims[{i}].critical" r 2
        ranges := ranges ++ [(vecEntry r 0, vecEntry r 1)]
      unless P.allOk unit 0 ranges top.toRat do
        throw (explainAll P unit w (!ps.isEmpty) 0 ranges top.toRat)
      claims := claims ++ [(w, .all ranges top.toRat)]
    | _, _, _ => throw s!"claims[{i}]: give either clear, or critical with upTo"
  if h : R.ok same = true ∧ (0 < R.n ∧ claims ≠ []) ∧
      ∀ c ∈ claims, (same = true ↔ c.1 ≠ .any) ∧ (R.pencil c.1).claimOk unit c.2 = true then
    return ⟨R, same, unit, claims, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- `verifyCriticalSpeeds` of a certificate's JSON value. -/
def verifyCriticalSpeedsOfJson (j : Json) : Except String VerifiedCriticalSpeeds := do
  let c ← fromJson? (α := CriticalSpeedsLit) j
  verifyCriticalSpeeds c

/-- Parse a JSON string and `verifyCriticalSpeeds` it. -/
def verifyCriticalSpeedsJson (s : String) : Except String VerifiedCriticalSpeeds := do
  let j ← Json.parse s
  verifyCriticalSpeedsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalRotorCriticalSpeed

open Englib.Run Englib.Cert

/-- One claim in words. -/
def claimText (u : FreqUnit) : Rotor.Whirl × SpeedClaim → String
  | (w, .clear lo hi) => s!"no {whirlName w} from {showDec lo 6} to {showDecUp hi 6} {u.name}"
  | (w, .all [] top) => s!"no {whirlName w} up to {showDec top 6} {u.name}"
  | (w, .all rs top) =>
    let ranges := rs.map fun (a, b) => s!"[{showDec a 6}, {showDecUp b 6}]"
    s!"every {whirlName w} up to {showDec top 6} {u.name} lies in {", ".intercalate ranges}, and \
      each of these holds one"

/-- Checks `critical-speeds` certificates. -/
def checkCriticalSpeeds : KindCheck := .json fun j => do
  let V ← verifyCriticalSpeedsOfJson j
  pure ("critical-speeds-located",
    s!"  ({"; ".intercalate (V.claims.map (claimText V.unit))}{if V.R.ps.isEmpty then "" else
      "; for every value of the uncertain stiffnesses"}); ",
    ["M, G and K are the right model of the rotor and its supports (small motions)",
      "damping is not included; a rotor can also be unstable (oil whip, damping in the shaft)",
      "the ranges cover the running speeds, with margins"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "critical-speeds", check := checkCriticalSpeeds }]

end Englib.Cert.Kinds.MechanicalRotorCriticalSpeed
