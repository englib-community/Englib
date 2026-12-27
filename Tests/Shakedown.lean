/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: shakedown

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib Englib.Shakedown

/-- A bar that carries part of the one load and yields at ± 10. -/
def heatedBar (name : String) : String :=
  "{\"name\":\"" ++ name ++ "\",\"equilibrium\":[[{\"equation\":0,\"value\":1}]]," ++
  "\"flexibility\":[[1]],\"limits\":[{\"normal\":[1],\"limit\":10},{\"normal\":[-1],\"limit\":10}]}"

/-- Two bars that carry 9, one of them heated: shakedown factor 4/3. -/
def heatedBars (required rest : String) (hotForces : String := "[[-1.5],[10.5]]") : String :=
  "{\"kind\":\"shakedown\",\"equations\":1,\"parts\":[" ++ heatedBar "a" ++ "," ++ heatedBar "b" ++
  "],\"corners\":[{\"name\":\"cold\",\"load\":[9],\"forces\":[[4.5],[4.5]]," ++
  "\"displacement\":[4.5]},{\"name\":\"hot\",\"load\":[9],\"imposed\":[[12],[0]],\"forces\":" ++
  hotForces ++ ",\"displacement\":[10.5]}],\"required\":" ++ required ++ "," ++ rest ++ "}"

/-- The residual forces (4, -4) at the factor 4/3. -/
def heldBy : String := "\"factor\":\"4/3\",\"residual\":[[4],[-4]]"

/-- Bar a yields when cold and bar b when hot, by the same amount. -/
def ratchet : String :=
  "\"mechanism\":{\"displacement\":[1],\"multipliers\":[[[1,0],[0,0]],[[0,0],[1,0]]]}"

/-- The verdict: 1 shakes down, 2 never does, or the message. -/
def shakedownSays (s : String) : Except String Nat :=
  (Englib.Cert.verifyShakedownJson s).map fun V =>
    match V.result with | .settles .. => 1 | .fails .. => 2

/-- The message of a refusal contains `t`. -/
def shakedownRefused (s t : String) : Bool :=
  match shakedownSays s with | .ok _ => false | .error e => (e.splitOn t).length == 2

#guard shakedownSays (heatedBars "1" heldBy) matches .ok 1
#guard shakedownSays (heatedBars "1.33" (heldBy ++ "," ++ ratchet)) matches .ok 1
#guard shakedownSays (heatedBars "1.34" ratchet) matches .ok 2
-- the bounds are strict on both sides
#guard shakedownRefused (heatedBars "\"4/3\"" heldBy) "is not above the required"
#guard shakedownRefused (heatedBars "\"4/3\"" ratchet) "is not below the required"
#guard shakedownRefused (heatedBars "1" "\"factor\":\"4/3\",\"residual\":[[4],[-3]]")
  "not self-balanced"
#guard shakedownRefused (heatedBars "1" "\"factor\":\"4/3\",\"residual\":[[3],[-3]]") "beyond its"
#guard shakedownRefused (heatedBars "1" heldBy "[[-1],[10]]") "the elastic strain is"
#guard shakedownRefused (heatedBars "1" heldBy "[[-1],[9]]") "the elastic forces give"
#guard shakedownRefused (heatedBars "0" heldBy) "required: must be above 0"
#guard shakedownRefused (heatedBars "1" "\"factor\":2") "go together"
#guard shakedownRefused (heatedBars "2"
  "\"mechanism\":{\"displacement\":[1],\"multipliers\":[[[1,0],[0,0]],[[0,0],[0,0]]]}") "do not fit"
#guard shakedownRefused (heatedBars "2"
  "\"mechanism\":{\"displacement\":[-1],\"multipliers\":[[[-1,0],[0,0]],[[0,0],[-1,0]]]}")
  "a multiplier is negative"

/-- One bar with no load, whose life is to stay at rest: the equations of `History` can be met. -/
noncomputable example : History (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Set.Icc (-1) 1) {0} where
  load _ := 0
  s _ := 0
  e _ := 0
  rate _ := 0
  work _ := 0
  load_mem _ _ := rfl
  balance _ _ := by simp
  fits _ _ := ⟨0, by simp⟩
  yield _ _ := by constructor <;> intro i <;> simp
  flow _ _ _ _ := by simp
  e_cont := continuousOn_const
  e_deriv t _ := hasDerivWithinAt_const t _ _
  work_cont := continuousOn_const
  work_deriv t _ := by simpa using hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)
  e_zero := rfl
  work_zero := rfl
