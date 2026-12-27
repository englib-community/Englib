/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: laminates of thin plies (`laminate`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if its
Boolean is `false`.

Hand solution: plies of 1/4 mm at 0, 90, 90, 0 degrees, moduli 140 000 and 10 000 MPa, Poisson's
ratio 0. A force of 300 N/mm gives the strain `300 / 75 000 = 0.004`, 560 MPa along the fibres at 0
degrees and 40 MPa across those at 90 degrees: `40 / 50 = 0.8` of the strength.
-/

open Englib.Cert Englib.Laminate

namespace Englib.Tests.Laminate

/-- The greatest value of the criterion, if the certificate passes. -/
def peakOf (s : String) : Option Rat :=
  (verifyLaminateJson s).toOption.map fun V => (worstPly V.data).1

/-- Whether a certificate is refused with a message that contains `t`. -/
def refusedWith (t s : String) : Bool :=
  match verifyLaminateJson s with
  | .ok _ => false
  | .error e => (e.splitOn t).length > 1

/-- A ply with a direction. -/
def ply (dir : String) : String :=
  s!"\{\"material\":\"m\",\"thickness\":\"1/4\",\"direction\":{dir}}"

/-- A cross ply. -/
def cross : String := ",".intercalate [ply "[1,0]", ply "[0,1]", ply "[0,1]", ply "[1,0]"]

/-- A certificate: plies, forces, moments, and the end of the material. -/
def cert (plies : String := cross) (forces : String := "[[300,300],[0,0],[0,0]]")
    (moments : String := "[[0,0],[0,0],[0,0]]") (criterion : String := "max-stress")
    (nu : String := "0") (more : String := "") : String :=
  s!"\{\"kind\":\"laminate\",\"criterion\":\"{criterion}\",\"materials\":[\{\"name\":\"m\",\
  \"e1\":140000,\"e2\":10000,\"g12\":5000,\"nu12\":{nu},\"xt\":1500,\"xc\":1200,\"yt\":50,\
  \"yc\":250,\"s\":70{more}}],\"plies\":[{plies}],\"forces\":{forces},\"moments\":{moments}}"

#guard peakOf cert = some (4 / 5)
#guard refusedWith "ply 1 (m, 90" (cert (forces := "[[300,400],[0,0],[0,0]]"))
-- pure shear: 35 N/mm over 1 mm is 35 MPa in every ply, half of the strength
#guard peakOf (cert (forces := "[[0,0],[0,0],[-35,20]]")) = some (1 / 2)
-- one ply bent along its fibres: `6 M / h²` at its faces, with `h = 1/4` and `M = 5`: 480 MPa, in
-- compression `480 / 1200`
#guard peakOf (cert (plies := ply "[1,0]") (forces := "[[0,0],[0,0],[0,0]]")
  (moments := "[[5,5],[0,0],[0,0]]")) = some (2 / 5)
-- a pull at 3-4-5 directions: one ply, `σ₁ = 0.36 σ`, `σ₂ = 0.64 σ`, `τ = −0.48 σ` with `σ = 40`
#guard peakOf (cert (plies := ply "[\"3/5\",\"4/5\"]") (forces := "[[10,10],[0,0],[0,0]]")
  (nu := "\"3/10\"")) = some (64 * 40 / 100 / 50)
-- Tsai–Wu of a pull across the fibres at its strength is 1, and along them at the strength in
-- compression too
#guard peakOf (cert (plies := ply "[0,1]") (forces := "[[\"25/2\",\"25/2\"],[0,0],[0,0]]")
  (criterion := "tsai-wu") (more := ",\"f12\":0")) = some 1
#guard peakOf (cert (plies := ply "[1,0]") (forces := "[[-300,-300],[0,0],[0,0]]")
  (criterion := "tsai-wu") (more := ",\"f12\":\"-1/200000\"")) = some 1

#guard refusedWith "exactly 1" (cert (plies := ply "[\"7/10\",\"7/10\"]"))
#guard refusedWith "f12: required" (cert (criterion := "tsai-wu"))
#guard refusedWith "f12: only" (cert (more := ",\"f12\":0"))
#guard refusedWith "without bound" (cert (criterion := "tsai-wu") (more := ",\"f12\":1"))
#guard refusedWith "nu12" (cert (nu := "4"))
#guard refusedWith "at least one ply" (cert (plies := ""))
#guard refusedWith "is not in materials"
  (cert (plies := (ply "[1,0]").replace "material\":\"m" "material\":\"q"))
#guard refusedWith "thickness" (cert (plies := (ply "[1,0]").replace "1/4" "0"))
#guard refusedWith "least value is above" (cert (forces := "[[1,0],[0,0],[0,0]]"))
#guard refusedWith "3 rows" (cert (moments := "[[0,0]]"))

#guard [showShortUp (580277414 / 1000000000), showShortUp (1 / 3000), showShortUp (1 / 2),
    showShortUp (-1 / 3), showShortUp 0] =
  ["0.580278", "3.3334e-4", "0.5", "-0.333333", "0"]

/-- What a verified certificate gives an engineer: the greatest stress along the fibres. -/
example (V : VerifiedLaminate) (hc : V.data.crit = .maxStress) {n e : Pair ℝ}
    (hn : V.data.InRange n) (he : Englib.Laminate.Balanced V.data.layers e n)
    {p : Layer ℚ × Strength ℚ} (hp : p ∈ V.data.plies) {z : ℝ} (h1 : (p.1.z1 : ℝ) ≤ z)
    (h2 : z ≤ p.1.z2) :
    (p.1.real.stress (at_ e z)).x ≤ p.2.xt := by
  have := V.holds hn he hp h1 h2
  rw [hc] at this
  exact this.1.2

end Englib.Tests.Laminate
