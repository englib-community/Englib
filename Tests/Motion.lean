/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: vibrations over a band, critical speeds of rotors, linkages

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if its
Boolean is `false`. The cases are small enough to be solved by hand.
-/

open Englib Englib.Cert

namespace Englib.Tests.Motion

/-- `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The message of a refusal (empty for an accepted certificate). -/
def refusal {α : Type} : Except String α → String
  | .ok _ => ""
  | .error e => e

/-! ## Vibrations within limits over a band

A mass of 2 kg, a spring of 100 N/m, a damper of 4 N s/m and a force of 2.8 N: the peak is 0.1 m
exactly, at `ω = √48`. -/

/-- The certificate, with the damping, the band, the limit and more fields. -/
def shaken (c band limit : String) (more : String := "") : String :=
  "{\"kind\":\"frequency-response\",\"M\":[[2]],\"C\":[[" ++ c ++ "]],\"K\":[[100]],\"band\":" ++
    band ++ ",\"unit\":\"rad/s\",\"loads\":[{\"name\":\"push\",\"force\":[2.8]}]," ++
    "\"outputs\":[{\"name\":\"x\",\"displacement\":[1],\"limit\":" ++ limit ++ "}]" ++ more ++ "}"

/-- The answer. -/
def shakes (c band limit : String) (more : String := "") : String :=
  refusal (verifyFrequencyResponseJson (shaken c band limit more))

#guard shakes "4" "[0,20]" "0.1001" == ""
#guard has (shakes "4" "[0,20]" "0.0999") "reaches 0.1 at 6.928203 rad/s"
-- The limit is the peak itself: true, but out of reach of a proof with boxes.
#guard has (shakes "4" "[0,20]" "0.1" ",\"pieces\":200") "not proved"
-- Beside the peak the amplitude is far lower.
#guard shakes "4" "[8,20]" "0.067" == ""
-- Without damping there is a resonance at `√50 = 7.07`; away from it a steady motion exists.
#guard shakes "0" "[8,20]" "0.101" == ""
#guard shakes "0" "[7,8]" "1000" != ""
-- One frequency is a band too; an empty band, a negative damping and a zero limit are refused.
#guard shakes "4" "[7,7]" "0.1" == ""
#guard has (shakes "4" "[8,7]" "0.1") "band"
#guard has (shakes "-4" "[0,20]" "1") "gives energy"
#guard has (shakes "4" "[0,20]" "0") "above 0"
-- The spring adds from −10 to 10 N/m, then from −1 to 1: the peak moves and changes little.
#guard shakes "4" "[0,20]" "0.106"
  ",\"uncertain\":[{\"name\":\"k\",\"lo\":-10,\"hi\":10,\"K\":[[1]]}]" == ""
#guard has (shakes "4" "[0,20]" "0.1055"
  ",\"uncertain\":[{\"name\":\"k\",\"lo\":-10,\"hi\":10,\"K\":[[-1]]}]") "without negative"

/-- What an accepted certificate says: at every frequency of the band there is one steady motion,
within its limit at every time. -/
example (V : VerifiedFrequencyResponse) (f : ℝ) (h1 : (V.lo : ℝ) ≤ f) (h2 : f ≤ V.hi) (p : List ℝ)
    (hp : Response.InRanges p V.ps) : V.S.Good (V.S.at p) (V.unit.factor * f) :=
  V.within h1 h2 hp

/-! ## Critical speeds

A disc of 25 kg on a shaft of 10⁶ N/m, with a tilt held by 30 000 N m, 1 kg m² for the tilt and
2 kg m² for the spin: critical at 200 rad/s (both ways) and 100 rad/s (backward). -/

/-- The certificate, with its claims. -/
def disc (claims : String) (more : String := "") : String :=
  "{\"kind\":\"critical-speeds\",\"planes\":\"same\",\"M\":[[25,0],[0,1]],\"G\":[[0,0],[0,2]]," ++
    "\"K\":[[1000000,0],[0,30000]],\"unit\":\"rad/s\",\"claims\":" ++ claims ++ more ++ "}"

/-- The answer. -/
def turns (claims : String) (more : String := "") : String :=
  refusal (verifyCriticalSpeedsJson (disc claims more))

#guard turns "[{\"whirl\":\"forward\",\"critical\":[[199,201]],\"upTo\":100000}]" == ""
#guard turns "[{\"whirl\":\"backward\",\"critical\":[[99,101],[199,201]],\"upTo\":100000}]" == ""
#guard turns "[{\"whirl\":\"forward\",\"clear\":[0,199]}]" == ""
#guard has (turns "[{\"whirl\":\"backward\",\"clear\":[0,199]}]") "near 100"
#guard has (turns "[{\"whirl\":\"backward\",\"critical\":[[199,201]],\"upTo\":300}]") "near 100"
#guard has (turns "[{\"whirl\":\"forward\",\"critical\":[[99,101],[199,201]],\"upTo\":300}]")
  "no forward critical speed is shown"
#guard has (turns "[{\"whirl\":\"any\",\"clear\":[0,10]}]") "forward"
#guard has (turns "[{\"whirl\":\"forward\",\"clear\":[10,5]}]") "low"
-- A load that comes twice per turn: critical at half the speed (the tilt: `30 000 = Ω² (4 − 4)`).
#guard turns "[{\"whirl\":\"forward\",\"critical\":[[99,101]],\"upTo\":150}]"
  ",\"multiple\":2" == ""
-- With both planes written out, the forward and the backward whirls are found together.
#guard refusal (verifyCriticalSpeedsJson (
  "{\"kind\":\"critical-speeds\",\"planes\":\"different\"," ++
  "\"M\":[[1,0],[0,1]],\"G\":[[0,2],[-2,0]],\"K\":[[30000,0],[0,30000]],\"unit\":\"rad/s\"," ++
  "\"claims\":[{\"whirl\":\"any\",\"critical\":[[99,101]],\"upTo\":100000}]}")) == ""
-- A stiffer second plane: the critical speed is where `(K₁ − Ω²)(K₂ − Ω²) = 4 Ω⁴`.
#guard refusal (verifyCriticalSpeedsJson (
  "{\"kind\":\"critical-speeds\",\"planes\":\"different\"," ++
  "\"M\":[[1,0],[0,1]],\"G\":[[0,2],[-2,0]],\"K\":[[30000,0],[0,40000]],\"unit\":\"rad/s\"," ++
  "\"claims\":[{\"whirl\":\"any\",\"critical\":[[107,108]],\"upTo\":100000}]}")) == ""

/-- What an accepted certificate says: no critical speed is missed. -/
example (V : VerifiedCriticalSpeeds) {w : Rotor.Whirl} {ranges : List (ℚ × ℚ)} {top : ℚ}
    (hc : (w, SpeedClaim.all ranges top) ∈ V.claims) {p : List ℝ}
    (hp : Response.InRanges p V.R.ps) {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ top)
    (hf : V.Critical p w f) : ∃ r ∈ ranges, (r.1 : ℝ) < f ∧ f < r.2 :=
  V.none_missed hc hp h1 h2 hf

/-! ## Linkages

Pivots 7 apart, a crank of 1, a coupler and a rocker of 5: the angle between coupler and rocker goes
from 73.74° (`cos = 0.28`) to 106.26°, and the end of the rocker from `x = 20/7` to `x = 30/7`. -/

/-- The certificate, with the crank, the turn, the start and the limits. -/
def fourBar (crank turn start limits : String) : String :=
  "{\"kind\":\"linkage\",\"points\":[{\"name\":\"A\",\"fixed\":[0,0]}," ++
    "{\"name\":\"D\",\"fixed\":[7,0]},{\"name\":\"B\",\"around\":\"A\",\"at\":[" ++ crank ++
    ",0]},{\"name\":\"C\",\"start\":" ++ start ++ "}],\"links\":[" ++
    "{\"from\":\"B\",\"to\":\"C\",\"length\":5},{\"from\":\"C\",\"to\":\"D\",\"length\":5}]," ++
    "\"turn\":" ++ turn ++ ",\"startWithin\":0.1,\"limits\":[" ++ limits ++ "]}"

/-- The answer. -/
def moves (crank turn start limits : String) : String :=
  refusal (verifyLinkageJson (fourBar crank turn start limits))

/-- A full turn. -/
def full : String := "{\"from\":0,\"to\":360}"

/-- A limit on the transmission angle. -/
def angleLimit (lo hi : String) : String :=
  "{\"name\":\"mu\",\"type\":\"angle\",\"points\":[\"B\",\"C\",\"D\"],\"min\":" ++ lo ++
    ",\"max\":" ++ hi ++ "}"

#guard moves "1" full "[4,4]" (angleLimit "73.7" "106.3") == ""
#guard has (moves "1" full "[4,4]" (angleLimit "74" "106.3")) "broken"
#guard moves "1" full "[4,4]"
  ("{\"name\":\"x\",\"type\":\"position\",\"points\":[\"C\"]," ++
    "\"direction\":[1,0],\"min\":2.857,\"max\":4.286}") == ""
-- The other way to assemble it, below the line of the pivots.
#guard moves "1" full "[4,-4]" "" == ""
-- Part of a turn, across the end of a half-turn; a full turn that starts elsewhere.
#guard moves "1" "{\"from\":60,\"to\":200}" "[4.25,4.17]" "" == ""
#guard moves "1" "{\"from\":90,\"to\":450}" "[4,4]" "" == ""
-- A start that is not a position of the mechanism.
#guard has (moves "1" full "[4,5]" "") "not within"
-- A crank of 4: the joints would need `BD = 11 > 10`, so the crank stops before 180°.
#guard has (moves "4" full "[5.5,4.77]" "") "no motion was found past"
#guard moves "4" "{\"from\":0,\"to\":120}" "[5.5,4.77]" "" == ""

/-- What an accepted certificate says over a full turn: one continuous motion that repeats. -/
example (V : VerifiedLinkage) (h : V.to = V.from_ + 360) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧ (∀ θ, X (θ + 2 * Real.pi) = X θ) ∧
      ∀ θ, V.Good θ (X θ) := by
  obtain ⟨X, h1, h2, h3, -⟩ := V.repeats h
  exact ⟨X, h1, h2, h3⟩

end Englib.Tests.Motion
