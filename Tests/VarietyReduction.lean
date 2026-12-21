/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Variety reduction

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

/-- An integer as a JSON rational. -/
def vjr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- A row of JSON rationals. -/
def vjrow (xs : List Int) : String := "[" ++ ",".intercalate (xs.map vjr) ++ "]"

/-! ## Variety reduction -/

/-- Two uses of bolts with diameter 10: one needs length at least 30, the other at least 50.
Types: `10x30` (cost 1 per part), `10x50` (cost 2), `8x60` (cost 1); keeping a type costs 5. -/
def bolts (maxTypes : Nat) (chosen assign : List Nat) (prices : List Int) (typePrice : Int) :
    String :=
  "{\"kind\":\"variety-reduction\",\"properties\":[\"diameter\",\"length\"],\"types\":[" ++
  ",".intercalate ([("10x30", 10, 30, 1), ("10x50", 10, 50, 2), ("8x60", 8, 60, 1)].map
    fun (n, d, l, c) => "{\"name\":\"" ++ n ++ "\",\"values\":" ++ vjrow [d, l] ++
      ",\"unitCost\":" ++ vjr c ++ ",\"typeCost\":" ++ vjr 5 ++ "}") ++
  "],\"rules\":[{\"property\":0,\"relation\":\"equal\"}," ++
  "{\"property\":1,\"relation\":\"atLeast\"}],\"uses\":[" ++
  "{\"name\":\"a\",\"quantity\":" ++ vjr 10 ++ ",\"need\":" ++ vjrow [10, 30] ++ "}," ++
  "{\"name\":\"b\",\"quantity\":" ++ vjr 4 ++ ",\"need\":" ++ vjrow [10, 50] ++ "}]," ++
  "\"maxTypes\":" ++ toString maxTypes ++ ",\"chosen\":" ++ toString chosen ++
  ",\"assign\":" ++ toString assign ++ ",\"prices\":" ++ vjrow prices ++
  ",\"typePrice\":" ++ vjr typePrice ++ "}"

/- One type for both uses: `10x50`, cost 10·2 + 4·2 + 5 = 33. With one type, it is the only
choice, and the prices (20, 18) with type price 5 prove the bound 20 + 18 - 5 = 33 exactly. -/
#guard match Cert.verifyVarietyReductionJson (bolts 1 [1] [1, 1] [20, 18] 5) with
  | .ok V => V.cost == 33 && V.lower == 33
  | .error _ => false

/- Two types: 10·1 + 4·2 + 10 = 28 (accepted with the trivial bound 0). -/
#guard match Cert.verifyVarietyReductionJson (bolts 2 [0, 1] [0, 1] [0, 0] 0) with
  | .ok V => V.cost == 28 && V.lower == 0
  | .error _ => false

/- Refused: two types kept, at most one allowed. -/
#guard (Cert.verifyVarietyReductionJson (bolts 1 [0, 1] [0, 1] [0, 0] 0)).toBool == false

/- Refused: use `b` (length 50) gets the 30 mm bolt. -/
#guard (Cert.verifyVarietyReductionJson (bolts 1 [0] [0, 0] [0, 0] 0)).toBool == false

/- Refused: use `a` (diameter 10) gets the 8 mm bolt, though it is long enough. -/
#guard (Cert.verifyVarietyReductionJson (bolts 2 [2, 1] [2, 1] [0, 0] 0)).toBool == false

/- Refused: use `a` gets a type that is not kept. -/
#guard (Cert.verifyVarietyReductionJson (bolts 1 [1] [0, 1] [0, 0] 0)).toBool == false

/- Refused: prices that claim more than any choice could cost (a bound of 40 > 33). -/
#guard (Cert.verifyVarietyReductionJson (bolts 1 [1] [1, 1] [30, 10] 0)).toBool == false

/-- No choice of at most `K` types is cheaper than a verified one by more than its gap. -/
example (V : Cert.VerifiedVarietyReduction) {chosen : Fin V.T → Bool}
    {assign : Fin V.d → Fin V.T} (h : V.problem.Feasible V.K chosen assign) :
    V.cost ≤ V.problem.cost chosen assign + (V.cost - V.lower) :=
  V.near_optimal h
