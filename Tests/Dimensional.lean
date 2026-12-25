/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: dimensional analysis (`pi-groups`, `similitude`, `normalized-equation`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- The quantities of a pendulum: period, length, gravity, mass. -/
def daPendulum : String :=
  "\"quantities\":[{\"name\":\"t\",\"unit\":\"s\"},{\"name\":\"L\",\"unit\":\"m\"}," ++
  "{\"name\":\"g\",\"unit\":\"m/s2\"},{\"name\":\"M\",\"unit\":\"kg\"}]"

/-- A `pi-groups` certificate for the pendulum with the given groups and extra fields. -/
def daPi (groups : String) (extra : String := "") : String :=
  "{\"kind\":\"pi-groups\"," ++ daPendulum ++ ",\"groups\":[" ++ groups ++ "]" ++ extra ++ "}"

/-- The group `t² g / L`. -/
def daTg : String := "{\"name\":\"P\",\"exponents\":{\"t\":2,\"g\":1,\"L\":-1}}"

/-- Whether a `pi-groups` certificate is accepted. -/
def piOk (s : String) : Bool := (Cert.verifyPiGroupsJson s).toBool

/- Accepted: 4 quantities, 3 independent dimensions, one group (the mass is alone in its
dimension, so it is a repeating quantity and in no group). -/
#guard piOk (daPi daTg)
/- Accepted: the same group with a fractional exponent, `t √(g/L)`. -/
#guard piOk (daPi "{\"name\":\"P\",\"exponents\":{\"t\":1,\"g\":\"1/2\",\"L\":\"-1/2\"}}")
/- Refused: not dimensionless. -/
#guard !piOk (daPi "{\"name\":\"P\",\"exponents\":{\"t\":2,\"g\":1}}")
/- Refused: two groups where one is needed. -/
#guard !piOk (daPi (daTg ++ "," ++ "{\"name\":\"Q\",\"exponents\":{\"t\":4,\"g\":2,\"L\":-2}}"))
/- Refused: no group. -/
#guard !piOk (daPi "")
/- Refused: an unknown quantity. -/
#guard !piOk (daPi "{\"name\":\"P\",\"exponents\":{\"T\":2,\"g\":1,\"L\":-1}}")
/- Refused: repeating quantities that are not dimensionally independent. -/
#guard !piOk (daPi daTg ",\"repeating\":[\"L\",\"g\",\"t\"]")
/- Accepted: other repeating quantities, given. -/
#guard piOk (daPi daTg ",\"repeating\":[\"L\",\"g\",\"M\"]")

/-- Values of the pendulum: a 1 m pendulum with a period of 2 s under 9.81 m/s². -/
def daVals : String := ",\"values\":{\"t\":2,\"L\":1,\"g\":9.81,\"M\":3}"

/- Accepted: `t² g / L = 39.24` is in `[39, 40]`. -/
#guard piOk (daPi daTg (daVals ++ ",\"bounds\":[{\"group\":\"P\",\"lower\":39,\"upper\":40}]"))
/- Refused: not in `[0, 39]`. -/
#guard !piOk (daPi daTg (daVals ++ ",\"bounds\":[{\"group\":\"P\",\"upper\":39}]"))
/- Accepted with the fractional group: `t √(g/L) ≈ 6.264` in `[6.26, 6.27]` (compared squared,
exactly). -/
#guard piOk (daPi "{\"name\":\"P\",\"exponents\":{\"t\":1,\"g\":\"1/2\",\"L\":\"-1/2\"}}"
  (daVals ++ ",\"bounds\":[{\"group\":\"P\",\"lower\":6.26,\"upper\":6.27}]"))
/- Refused: `6.264` is not below `6.26`. -/
#guard !piOk (daPi "{\"name\":\"P\",\"exponents\":{\"t\":1,\"g\":\"1/2\",\"L\":\"-1/2\"}}"
  (daVals ++ ",\"bounds\":[{\"group\":\"P\",\"upper\":6.26}]"))
/- Refused: bounds without values. -/
#guard !piOk (daPi daTg ",\"bounds\":[{\"group\":\"P\",\"upper\":39}]")
/- Refused: a negative value. -/
#guard !piOk (daPi daTg ",\"values\":{\"t\":-2,\"L\":1,\"g\":9.81,\"M\":3}")
/- Refused: a value in a unit whose size involves π. -/
#guard !piOk ("{\"kind\":\"pi-groups\",\"quantities\":[{\"name\":\"a\",\"unit\":\"°\"}]," ++
  "\"groups\":[{\"name\":\"A\",\"exponents\":{\"a\":1}}],\"values\":{\"a\":30}}")
/- Accepted: an angle is a group by itself, without values. -/
#guard piOk ("{\"kind\":\"pi-groups\",\"quantities\":[{\"name\":\"a\",\"unit\":\"°\"}]," ++
  "\"groups\":[{\"name\":\"A\",\"exponents\":{\"a\":1}}]}")

/-- A pendulum model and prototype: periods measured on a 1 m model, predicted for a 4 m one. -/
def daSim (protoL : String) (extra : String := "") : String :=
  "{\"kind\":\"similitude\"," ++ daPendulum ++ ",\"groups\":[" ++ daTg ++ "]," ++
  "\"model\":{\"t\":2,\"L\":1,\"g\":9.81,\"M\":3},\"prototype\":{\"L\":" ++ protoL ++
  ",\"g\":9.81,\"M\":50},\"target\":\"t\"" ++ extra ++ "}"

/-- Whether a `similitude` certificate is accepted. -/
def simOk (s : String) : Bool := (Cert.verifySimilitudeJson s).toBool

/- Accepted: the 4 m pendulum's period is 4 s (`t²` scales as `L`); the prediction is given
since the period has exponent 2 in the group. -/
#guard simOk (daSim "4" ",\"prediction\":4")
/- Refused: the period has exponent 2, so the prediction must be given. -/
#guard !simOk (daSim "4")
/- Refused: a wrong prediction. -/
#guard !simOk (daSim "4" ",\"prediction\":3")
/-- The pendulum written with `t √(g/L)`, with extra fields. -/
def daSimHalf (extra : String) : String :=
  "{\"kind\":\"similitude\"," ++ daPendulum ++
  ",\"groups\":[{\"name\":\"P\",\"exponents\":{\"t\":1,\"g\":\"1/2\",\"L\":\"-1/2\"}}]," ++
  "\"model\":{\"t\":2,\"L\":1,\"g\":9.81,\"M\":3},\"prototype\":{\"L\":4," ++
  "\"g\":9.81,\"M\":50},\"target\":\"t\"" ++ extra ++ "}"

/- Refused: with fractional exponents the prediction is not computed (it may be irrational). -/
#guard !simOk (daSimHalf "")
/- Accepted: given, it is checked exactly (compared squared). -/
#guard simOk (daSimHalf ",\"prediction\":4")
/- Refused: a wrong one. -/
#guard !simOk (daSimHalf ",\"prediction\":\"401/100\"")
/- Refused: the target given on the prototype. -/
#guard !simOk ("{\"kind\":\"similitude\"," ++ daPendulum ++ ",\"groups\":[" ++ daTg ++ "]," ++
  "\"model\":{\"t\":2,\"L\":1,\"g\":9.81,\"M\":3},\"prototype\":{\"t\":4,\"L\":4," ++
  "\"g\":9.81,\"M\":50},\"target\":\"t\",\"prediction\":4}")

/-- A drag model: force on a model and on a prototype, with the Reynolds number matched. -/
def daDrag (protoV : String) (extra : String := "") : String :=
  "{\"kind\":\"similitude\",\"quantities\":[{\"name\":\"F\",\"unit\":\"N\"}," ++
  "{\"name\":\"rho\",\"unit\":\"kg/m3\"},{\"name\":\"v\",\"unit\":\"m/s\"}," ++
  "{\"name\":\"D\",\"unit\":\"m\"},{\"name\":\"mu\",\"unit\":\"Pa s\"}],\"groups\":[" ++
  "{\"name\":\"C\",\"exponents\":{\"F\":1,\"rho\":-1,\"v\":-2,\"D\":-2}}," ++
  "{\"name\":\"Re\",\"exponents\":{\"rho\":1,\"v\":1,\"D\":1,\"mu\":-1}}]," ++
  "\"model\":{\"F\":2,\"rho\":1000,\"v\":4,\"D\":0.1,\"mu\":0.001}," ++
  "\"prototype\":{\"rho\":1000,\"v\":" ++ protoV ++ ",\"D\":0.4,\"mu\":0.001}," ++
  "\"target\":\"F\"" ++ extra ++ "}"

/- Accepted: Reynolds matched at 1 m/s; the force predicted, `2 · (1/4)² · 4² = 2` N. -/
#guard (Cert.verifySimilitudeJson (daDrag "1")).toOption.map (·.predUnit) == some 2
/- Refused: the Reynolds number differs at 2 m/s. -/
#guard !simOk (daDrag "2")
/- Accepted: the same with the Reynolds number declared unmatched. -/
#guard simOk (daDrag "2" ",\"unmatched\":[\"Re\"]")
/- Refused: the target's own group cannot be unmatched. -/
#guard !simOk (daDrag "1" ",\"unmatched\":[\"C\"]")

/-- A mass-spring-damper normalized by `K X`, the time scale `T` a reference. -/
def daOsc (g0 : String) (k0 : String := "1") : String :=
  "{\"kind\":\"normalized-equation\",\"quantities\":[{\"name\":\"m\",\"unit\":\"kg\"}," ++
  "{\"name\":\"k\",\"unit\":\"N/m\"},{\"name\":\"a\",\"unit\":\"m/s2\"}," ++
  "{\"name\":\"x\",\"unit\":\"m\"},{\"name\":\"F\",\"unit\":\"N\"}],\"references\":[" ++
  "{\"name\":\"M\",\"unit\":\"kg\"},{\"name\":\"K\",\"unit\":\"N/m\"}," ++
  "{\"name\":\"X\",\"unit\":\"m\"},{\"name\":\"T\",\"unit\":\"s\"}],\"scales\":{" ++
  "\"m\":{\"M\":1},\"k\":{\"K\":1},\"a\":{\"X\":1,\"T\":-2},\"x\":{\"X\":1}," ++
  "\"F\":{\"K\":1,\"X\":1}},\"terms\":[{\"coefficient\":1,\"factors\":{\"m\":1,\"a\":1}}," ++
  "{\"coefficient\":1,\"factors\":{\"k\":1,\"x\":1}},{\"coefficient\":-1," ++
  "\"factors\":{\"F\":1}}],\"reference\":{\"coefficient\":1,\"group\":{\"K\":1,\"X\":1}}," ++
  "\"normalized\":[{\"coefficient\":1,\"group\":" ++ g0 ++ "},{\"coefficient\":" ++ k0 ++
  "},{\"coefficient\":-1}]}"

/-- Whether a `normalized-equation` certificate is accepted. -/
def neOk (s : String) : Bool := (Cert.verifyNormalizedEquationJson s).toBool

/- Accepted: the first coefficient is the group `M / (K T²)`. -/
#guard neOk (daOsc "{\"M\":1,\"K\":-1,\"T\":-2}")
/- Refused: the group without the time scale is not dimensionless. -/
#guard !neOk (daOsc "{\"M\":1,\"K\":-1}")
/- Refused: a wrong number. -/
#guard !neOk (daOsc "{\"M\":1,\"K\":-1,\"T\":-2}" "2")
/- Refused: a scale in the wrong unit (the force scaled by `K` alone). -/
#guard !neOk ((daOsc "{\"M\":1,\"K\":-1,\"T\":-2}").replace "\"F\":{\"K\":1,\"X\":1}"
  "\"F\":{\"K\":1}")

/- The Π theorem holds for any verified certificate. -/
example (V : Cert.VerifiedPiGroups) (f : (Fin V.S.P.n → ℝ) → ℝ)
    (hf : ∀ lam : Fin V.S.P.m → ℝ, (∀ b, 0 < lam b) → ∀ x : Fin V.S.P.n → ℝ, (∀ q, 0 < x q) →
      f (V.S.P.rescale lam x) = f x) :
    ∃ F : (Fin V.S.P.k → ℝ) → ℝ, ∀ x : Fin V.S.P.n → ℝ, (∀ q, 0 < x q) →
      f x = F (fun i => V.S.P.groupValue i x) :=
  V.pi_theorem f hf

end Englib.Tests
