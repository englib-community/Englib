/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Measurement uncertainty

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- A fraction in JSON. -/
def uq (n d : Int) : String := s!"\{\"num\": {n}, \"den\": {d}}"
/-- An input in JSON. -/
def uInp (nm : String) (e u lo hi : String) : String :=
  s!"\{\"name\": \"{nm}\", \"estimate\": {e}, \"uncertainty\": {u}, \"lo\": {lo}, \"hi\": {hi}}"
/-- Power `P = V I`: 230 V ± 0.5 V within [229, 231], 10 A ± 0.05 A within [9.9, 10.1]. -/
def uPower (claim : String) (ind : Bool) : String :=
  "{\"kind\": \"measurement-uncertainty\", \"formula\": {\"op\": \"mul\", \"args\": " ++
  "[{\"input\": 0}, {\"input\": 1}]}, \"inputs\": [" ++
  uInp "voltage" (uq 230 1) (uq 1 2) (uq 229 1) (uq 231 1) ++ ", " ++
  uInp "current" (uq 10 1) (uq 1 20) (uq 99 10) (uq 101 10) ++
  s!"], \"uncertainty\": {claim}, \"independent\": {ind}}"
/-- A length by comparison `l = l_s − d`, two inputs of 0.3 and 0.4. -/
def uDiff (claim : String) (ind : Bool) : String :=
  "{\"kind\": \"measurement-uncertainty\", \"formula\": {\"op\": \"sub\", \"args\": " ++
  "[{\"input\": 0}, {\"input\": 1}]}, \"inputs\": [" ++
  uInp "gauge" (uq 50 1) (uq 3 10) (uq 49 1) (uq 51 1) ++ ", " ++
  uInp "part" (uq 50 1) (uq 4 10) (uq 49 1) (uq 51 1) ++
  s!"], \"uncertainty\": {claim}, \"independent\": {ind}}"
/- Any correlation: Σ Lᵢ uᵢ = 10.1 · 0.5 + 231 · 0.05 = 16.6, so 17 is accepted, 16 refused. -/
#guard (Cert.verifyUncertaintyJson (uPower (uq 17 1) false)).toBool
#guard Cert.verifyUncertaintyJson (uPower (uq 16 1) false) matches .error _

/- The power is not linear: the GUM formula cannot be claimed exactly. -/
#guard Cert.verifyUncertaintyJson (uPower (uq 17 1) true) matches .error _

/- A difference is linear: with independent inputs, √(0.3² + 0.4²) = 0.5 is accepted; without
independence the bound is 0.3 + 0.4 = 0.7, so 0.5 is refused. -/
#guard (Cert.verifyUncertaintyJson (uDiff (uq 1 2) true)).toBool
#guard Cert.verifyUncertaintyJson (uDiff (uq 1 2) false) matches .error _

end Englib.Tests
