/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: rigid bodies in contact with dry friction

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib Englib.DryContact

/-- A block of weight 1 on a floor (one corner under its centre), pushed sideways by `push`. -/
def blockOnFloor (claim evidence friction push : String) : String :=
  "{\"kind\":\"friction-contact\",\"dim\":2,\"claim\":\"" ++ claim ++ "\",\"bodies\":[\"b\"]," ++
  "\"contacts\":[{\"name\":\"floor\",\"body\":0,\"normal\":[0,2],\"friction\":" ++ friction ++
  ",\"points\":[[0,0]]}],\"cases\":[{\"name\":\"push\",\"loads\":[{\"body\":0,\"point\":[0,0]," ++
  "\"force\":[" ++ push ++ ",-1]}]," ++ evidence ++ "}]}"

/-- Accepted? -/
def contactOk (s : String) : Bool :=
  match Englib.Cert.verifyFrictionContactJson s with | .ok _ => true | .error _ => false

/-- The message of a refusal contains `t`. -/
def contactRefused (s t : String) : Bool :=
  match Englib.Cert.verifyFrictionContactJson s with
  | .ok _ => false
  | .error e => (e.splitOn t).length == 2

-- at the limit of friction, a push of 0.3 with a coefficient of 0.3, whatever the normal's length
#guard contactOk (blockOnFloor "balance" "\"forces\":[[[-0.3,1]]]" "0.3" "0.3")
#guard contactRefused (blockOnFloor "balance" "\"forces\":[[[-0.3,1]]]" "0.29" "0.3")
  "needs a friction coefficient of about 0.301"
#guard contactRefused (blockOnFloor "balance" "\"forces\":[[[0.3,-1]]]" "0.3" "0.3") "pulls"
#guard contactRefused (blockOnFloor "balance" "\"forces\":[[[-0.3,1]]]" "0.3" "0.2")
  "is not in balance"
-- beyond the limit, a motion that slides by 1 and opens by 0.3 proves it
#guard contactOk (blockOnFloor "no-balance" "\"motion\":[[1,0.3,0]]" "0.3" "0.31")
#guard contactRefused (blockOnFloor "no-balance" "\"motion\":[[1,0.3,0]]" "0.3" "0.3")
  "no positive work"
#guard contactRefused (blockOnFloor "no-balance" "\"motion\":[[1,0.2,0]]" "0.3" "0.31")
  "does not open the contact"
-- unusable data
#guard contactRefused (blockOnFloor "balance" "\"forces\":[[[0,1]]]" "-0.1" "0") "not be negative"
#guard contactRefused (blockOnFloor "stays" "\"forces\":[[[0,1]]]" "0.1" "0") "claim: expected"
#guard contactRefused (blockOnFloor "balance" "\"motion\":[[0,0,0]]" "0.1" "0") "motion: only"

/-! ## What statics does not decide

A block of weight 100 between two walls, `μ = 1/4`. Forces that balance it exist (a squeeze of 200),
and no forces at all are also inside every cone: with those the block falls. The model has both. -/

/-- The two walls. -/
def walls : Fin 2 → Patch 1
  | 0 => ⟨0, none, ⟨1, 0, 0⟩, 1 / 4, [⟨0, 0, 0⟩]⟩
  | 1 => ⟨0, none, ⟨-1, 0, 0⟩, 1 / 4, [⟨1, 0, 0⟩]⟩

/-- The weight, on the line between the two points. -/
def weight : List (Load 1) := [⟨0, ⟨1 / 2, 0, 0⟩, ⟨0, -100, 0⟩, .zero⟩]

example : BalanceQ walls weight
    [⟨0, ⟨0, 0, 0⟩, ⟨200, 50, 0⟩⟩, ⟨1, ⟨1, 0, 0⟩, ⟨-200, 50, 0⟩⟩] := by decide +kernel

example : ∀ j, ConeQ (walls j).normal (walls j).mu .zero := by decide +kernel

/-- Smooth walls cannot hold it: it moves straight down, along both walls. -/
example : ¬CanHold (fun j => { walls j with mu := 0 }) (fun _ => 0) (loadTotal weight) :=
  not_canHold_of_escapeQ (m := fun _ => ⟨⟨0, -1, 0⟩, .zero⟩) (by decide +kernel)
    (by decide +kernel) (by intro j; simp)
