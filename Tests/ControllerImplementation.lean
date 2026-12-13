/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Controllers as implemented (fixed point, response times)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Fixed-point controller -/

/-- One state, `x⁺ = x/2 + u`, reading step `1/8`, gain `−1` with scale `1/8` (so `K_q = −1`),
errors `1/16`, `|x| ≤ 1`, 8-bit readings and accumulator. -/
def fixedPointCert (accBits : ℕ) : String :=
  "{\"kind\": \"fixed-point-controller\", \"A\": [[{\"num\": 1, \"den\": 2}]], " ++
  "\"B\": [[{\"num\": 1, \"den\": 1}]], \"gain\": [[-1]], \"scale\": {\"num\": 1, \"den\": 8}, " ++
  "\"step\": [{\"num\": 1, \"den\": 8}], \"measurementError\": [{\"num\": 1, \"den\": 16}], " ++
  "\"commandError\": {\"num\": 1, \"den\": 16}, \"stateBound\": [{\"num\": 1, \"den\": 1}], " ++
  s!"\"measurementBits\": 8, \"accumulatorBits\": {accBits}, " ++
  "\"P\": [[{\"num\": 1, \"den\": 1}]], \"lambda\": {\"num\": 437501, \"den\": 1000000}, " ++
  "\"kappa\": {\"num\": 933333, \"den\": 400000}, \"mu\": {\"num\": 1, \"den\": 64}, " ++
  "\"LM\": [[{\"num\": 1, \"den\": 1}, {\"num\": 0, \"den\": 1}], " ++
  "[{\"num\": 500000, \"den\": 187501}, {\"num\": 1, \"den\": 1}]], " ++
  "\"DM\": [{\"num\": 187501, \"den\": 1000000}, {\"num\": 470833, \"den\": 75000400000}], " ++
  "\"stateLimits\": [{\"L\": [[{\"num\": 1, \"den\": 1}, {\"num\": 0, \"den\": 1}], " ++
  "[{\"num\": 1, \"den\": 1}, {\"num\": 1, \"den\": 1}]], " ++
  "\"D\": [{\"num\": 1, \"den\": 1}, {\"num\": 0, \"den\": 1}]}]}"

/- The certificate passes with an 8-bit accumulator. -/
#guard (Cert.verifyFixedPointJson (fixedPointCert 8)).toBool

/- With a 4-bit accumulator (largest value 7), the readings up to `(1 + 1/16) · 8 = 8.5` would
overflow it: refused. -/
#guard !(Cert.verifyFixedPointJson (fixedPointCert 4)).toBool

/-! ## Response times -/

/- A response time of `0.15 s` with a period of `0.1 s` delays the command by 2 samples. -/
#guard ResponseTime.delaySamples (1 / 10 : ℚ) (15 / 100) = 2

/- A response time of exactly one period delays it by one sample. -/
#guard ResponseTime.delaySamples (1 / 10 : ℚ) (1 / 10) = 1

/-- Delays alternating between 2 samples (even steps) and 1 (odd steps): at step 5 the latest
command ready is the one of step 3 (step 4's arrives at 6). -/
example : ResponseTime.held (fun k => if k % 2 = 0 then 2 else 1) 5 = 3 := by decide

end Englib.Tests
