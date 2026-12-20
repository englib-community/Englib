/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: state machines with integer variables

Checks of `Englib.Core.StateMachine` and of the `state-machine` checker: a counter that counts
up to 3 and resets.
-/

namespace Englib.Tests.StateMachine

open Englib.StateMachine Englib.StateMachine.Machine

/-- A counter `n ∈ [0, 3]` in state 0: `tick` adds 1 below 3 and goes to state 1 at 3; in
state 1, `tick` resets to 0 and returns. -/
def counter : Machine where
  nS := 2
  range := #[(0, 3)]
  init := 0
  initVal := #[0]
  trans := #[
    ⟨0, 0, #[(0, 2)], 0, [⟨0, [(1, 0)], 1⟩]⟩,
    ⟨0, 0, #[(3, 3)], 1, []⟩,
    ⟨1, 0, #[(0, 3)], 0, [⟨0, [], 0⟩]⟩]

/-- The same, with the first guard up to 3: two transitions enabled at 3. -/
def overlap : Machine := { counter with trans := counter.trans.set! 0 ⟨0, 0, #[(0, 3)], 0, []⟩ }

/-- Group starts: transitions 0 and 1 form one group, 2 another. -/
def start (i : Nat) : Nat := if i == 2 then 2 else 0

#guard counter.deterministic start
#guard !overlap.deterministic start

/-- Split at 2: the left piece is in the guard of 0, the right in that of 1. -/
def tree0 : Cover := .split 0 2 (.leaf 0) (.leaf 1)

#guard counter.covers 0 counter.rangeCell tree0
#guard counter.covers 1 counter.rangeCell (.leaf 2)
#guard !counter.covers 0 counter.rangeCell (.leaf 0)
#guard !counter.covers 0 counter.rangeCell (.split 0 1 (.leaf 0) (.leaf 1))

/-- Runs: 0 →(0)→ 1 →(0)→ 2 →(0)→ 3, then to state 1. -/
def runs : Array Witness := #[
  ⟨0, #[0], none, 0⟩, ⟨0, #[1], some 0, 0⟩, ⟨0, #[2], some 1, 0⟩,
  ⟨0, #[3], some 2, 0⟩, ⟨1, #[3], some 3, 1⟩]

#guard counter.reachable runs (fun s => if s == 0 then 0 else 4)
-- A run that jumps from 1 to 3.
#guard !counter.reachable (runs.set! 2 ⟨0, #[3], some 1, 0⟩)
  (fun s => if s == 0 then 0 else 4)

/-- The JSON checker on the same counter. -/
def json : String := "{\"kind\": \"state-machine\",
  \"claims\": [\"deterministic\", \"no-deadlock\", \"reachable\"],
  \"states\": [\"count\", \"top\"], \"initial\": \"count\", \"events\": [\"tick\"],
  \"variables\": [{\"name\": \"n\", \"low\": 0, \"high\": 3, \"initial\": 0}],
  \"transitions\": [
    {\"from\": \"top\", \"event\": \"tick\", \"to\": \"count\",
     \"effect\": [{\"variable\": \"n\", \"const\": 0}]},
    {\"from\": \"count\", \"event\": \"tick\", \"to\": \"count\",
     \"guard\": [{\"variable\": \"n\", \"high\": 2}],
     \"effect\": [{\"variable\": \"n\", \"const\": 1,
                  \"terms\": [{\"variable\": \"n\", \"coefficient\": 1}]}]},
    {\"from\": \"count\", \"event\": \"tick\", \"to\": \"top\",
     \"guard\": [{\"variable\": \"n\", \"low\": 3}]}],
  \"noDeadlock\": [
    {\"state\": \"count\", \"tree\": {\"split\": \"n\", \"at\": 2, \"le\": {\"leaf\": 1},
                                    \"gt\": {\"leaf\": 2}}},
    {\"state\": \"top\", \"tree\": {\"leaf\": 0}}],
  \"runs\": [{\"state\": \"count\", \"values\": [0]},
    {\"state\": \"count\", \"values\": [1], \"parent\": 0, \"transition\": 1},
    {\"state\": \"count\", \"values\": [2], \"parent\": 1, \"transition\": 1},
    {\"state\": \"count\", \"values\": [3], \"parent\": 2, \"transition\": 1},
    {\"state\": \"top\", \"values\": [3], \"parent\": 3, \"transition\": 2}]}"

#guard (Cert.verifyStateMachineJson json).toBool
#guard !(Cert.verifyStateMachineJson (json.replace "\"high\": 2" "\"high\": 3")).toBool
#guard !(Cert.verifyStateMachineJson (json.replace "\"at\": 2" "\"at\": 1")).toBool
#guard !(Cert.verifyStateMachineJson (json.replace "\"values\": [3], \"parent\": 2"
  "\"values\": [2], \"parent\": 2")).toBool

end Englib.Tests.StateMachine
