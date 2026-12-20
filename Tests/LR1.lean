/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: LR(1) certificates

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib.Grammar Englib.Cert

namespace Englib.Tests.LR1

/-- Whether a `cfg-lr1` certificate passes. -/
def passes (s : String) : Bool := (verifyCfgLR1Json s).toOption.isSome

/-- The error of a refused certificate (empty if it passes). -/
def error (s : String) : String := match verifyCfgLR1Json s with
  | .ok _ => ""
  | .error e => e

/-- The grammar `E → E + n | n` (left-recursive, so not LL(1)). -/
def grammar : String :=
  "{\"terminals\":[\"n\",\"+\"],\"nonterminals\":[\"E\"],\"start\":\"E\",\"productions\":\
  [{\"lhs\":\"E\",\"rhs\":[\"E\",\"+\",\"n\"]},{\"lhs\":\"E\",\"rhs\":[\"n\"]}]}"

/-- An item with lookaheads `+` and the end. -/
def item (p d : Nat) : String :=
  s!"\{\"production\":{p},\"dot\":{d},\"lookaheads\":[\"+\"],\"end\":true}"

/-- A transition. -/
def edge (X : String) (t : Nat) : String := s!"\{\"symbol\":\"{X}\",\"state\":{t}}"

/-- A certificate for `grammar` with the given states (items and transitions). -/
def cert (states : List (List String × List String)) : String :=
  let st := states.map fun (is, gs) =>
    s!"\{\"items\":[{",".intercalate is}],\"goto\":[{",".intercalate gs}]}"
  s!"\{\"kind\":\"cfg-lr1\",\"grammar\":{grammar},\"nullable\":[],\"first\":[\{\"symbol\":\"E\",\
    \"tokens\":[\"n\"]}],\"states\":[{",".intercalate st}]}"

/-- Its LR(1) automaton (five states). -/
def good : List (List String × List String) :=
  [([item 0 0, item 1 0], [edge "E" 1, edge "n" 2]), ([item 0 1], [edge "+" 3]),
   ([item 1 1], []), ([item 0 2], [edge "n" 4]), ([item 0 3], [])]

#guard passes (cert good)
-- Without the closure item `E → • n` in state 0 (its transition on `n` is still there).
#guard (error (cert ((([item 0 0], [edge "E" 1, edge "n" 2])) :: good.tail))).startsWith
  "state 0 must contain"
-- Without the transition on `+`.
#guard (error (cert (good.set 1 ([item 0 1], [])))).startsWith "state 1 has"
-- Without FIRST(E): the sets are not closed.
#guard (error ((cert good).replace "\"tokens\":[\"n\"]" "\"tokens\":[]")).startsWith "FIRST(E)"
-- A reduce item added to the state that shifts `+`: a shift-reduce conflict.
#guard (error (cert (good.set 1 ([item 0 1, item 1 1], [edge "+" 3])))).startsWith
  "not LR(1) with this automaton"
-- A transition to a state that does not exist.
#guard (error (cert (good.set 4 ([item 0 3], [edge "n" 9])))).startsWith "states[4].goto[0].state"

/-- What a verified certificate gives. -/
example (V : VerifiedCfgLR1) : Unambiguous V.G V.start := V.unambiguous

end Englib.Tests.LR1
