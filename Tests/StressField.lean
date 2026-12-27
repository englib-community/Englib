/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: stress fields against strength criteria (`stress-field`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

Hand solutions: bending 130 and torsion 80 give a von Mises stress of `√(130² + 3 · 80²) = 190` and
a Tresca stress of `√(130² + 4 · 80²) = √42500 ≈ 206.155`; the state with every component 1 has the
principal stresses 3, 0, 0; pure shear `t` in one plane has the principal stresses `t, 0, −t`.
-/

open Englib.Cert Englib.StressField

namespace Englib.Tests.StressField

/-- The peak of a certificate in steps of the limits (millionths), if it passes. -/
def peakOf (s : String) : Option Nat := (verifyStressFieldJson s).toOption.map (·.peak.1)

/-- Whether a certificate is refused with a message that contains `t`. -/
def refusedWith (t s : String) : Bool :=
  match verifyStressFieldJson s with
  | .ok _ => false
  | .error e => (e.splitOn t).length > 1

/-- A certificate with the given criterion (JSON members), components and cases. -/
def cert (crit comps cases : String) : String :=
  s!"\{\"kind\":\"stress-field\",{crit},\"components\":{comps},\"cases\":{cases}}"

/-- The columns of a plane state. -/
def plane := "[\"xx\",\"yy\",\"xy\"]"
/-- The columns of a state in three dimensions. -/
def full := "[\"xx\",\"yy\",\"zz\",\"xy\",\"yz\",\"xz\"]"
/-- The von Mises criterion. -/
def mises (l : String) := s!"\"criterion\":\"von-mises\",\"limit\":{l}"
/-- The Tresca criterion. -/
def tresca (l : String) := s!"\"criterion\":\"tresca\",\"limit\":{l}"
/-- Bending 130, torsion 80 in either direction. -/
def shaft := "[{\"name\":\"b\",\"stress\":[[130,0,0]]},\
  {\"name\":\"t\",\"stress\":[[0,0,80]],\"factor\":[-1,1]}]"
/-- One load case with one point. -/
def one (row : String) := s!"[\{\"name\":\"a\",\"stress\":[{row}]}]"

-- The shaft: exactly 190, so 190/200 of the limit and 190/190; not 189.999.
#guard peakOf (cert (mises "200") plane shaft) = some 950000
#guard peakOf (cert (mises "190") plane shaft) = some 1000000
#guard refusedWith "point 0" (cert (mises "189.999") plane shaft)
#guard refusedWith "Tresca stress 206.155" (cert (tresca "200") plane shaft)
#guard peakOf (cert (tresca "206.2") plane shaft) = some 999784

-- Pure shear 1 in each plane: Tresca 2, von Mises √3, principal ±1.
#guard ["[0,0,0,1,0,0]", "[0,0,0,0,1,0]", "[0,0,0,0,0,1]"].all fun r =>
  peakOf (cert (tresca "4") full (one r)) = some 500000 &&
  peakOf (cert "\"criterion\":\"principal\",\"tension\":2,\"compression\":4" full (one r)) =
    some 500000 &&
  peakOf (cert "\"criterion\":\"principal\",\"tension\":4,\"compression\":2" full (one r)) =
    some 500000
-- Every component 1: principal stresses 3, 0, 0; with shear −1 in one plane: 2, 2, −1.
#guard peakOf (cert "\"criterion\":\"principal\",\"tension\":6" full (one "[1,1,1,1,1,1]")) =
  some 500000
#guard peakOf (cert "\"criterion\":\"principal\",\"compression\":1" full (one "[1,1,1,1,1,1]")) =
  some 0
#guard peakOf (cert "\"criterion\":\"principal\",\"tension\":4" full (one "[1,1,1,-1,1,1]")) =
  some 500000
#guard peakOf (cert "\"criterion\":\"principal\",\"compression\":2" full (one "[1,1,1,-1,1,1]")) =
  some 500000
-- Equal pressure in all directions: no von Mises or Tresca stress; Drucker–Prager 3 α p.
#guard peakOf (cert (mises "1") full (one "[-7,-7,-7,0,0,0]")) = some 0
#guard peakOf (cert (tresca "1") full (one "[-7,-7,-7,0,0,0]")) = some 0
#guard peakOf (cert "\"criterion\":\"drucker-prager\",\"alpha\":0.1,\"limit\":3" full
  (one "[5,5,5,0,0,0]")) = some 500000
#guard peakOf (cert "\"criterion\":\"drucker-prager\",\"alpha\":0.1,\"limit\":3" full
  (one "[-5,-5,-5,0,0,0]")) = some 0

-- A combination between the ends counts, and the ends that the program did not compute too:
-- 1 and 1 give 0 here, but 1 and −1 give 200.
#guard refusedWith "with the factors a 1, b -1" (cert (mises "150") plane
  "[{\"name\":\"a\",\"stress\":[[100,0,0]],\"factor\":[0,1]},\
    {\"name\":\"b\",\"stress\":[[-100,0,0]],\"factor\":[-1,1]}]")

-- The columns in another order.
#guard peakOf (cert (mises "200") "[\"xy\",\"yy\",\"xx\"]" (one "[80,0,130]")) = some 950000

-- Malformed certificates.
#guard refusedWith "plane stress" (cert (mises "1") "[\"xx\",\"yy\"]" (one "[1,1]"))
#guard refusedWith "given twice" (cert (mises "1") "[\"xx\",\"yy\",\"xy\",\"xy\"]"
  (one "[1,1,1,1]"))
#guard refusedWith "3 columns" (cert (mises "1") full (one "[1,1,1]"))
#guard refusedWith "row 1" (cert (mises "1") plane "[{\"name\":\"a\",\"stress\":[[1,1,1],[1]]}]")
#guard refusedWith "at least one point" (cert (mises "1") plane "[{\"name\":\"a\",\"stress\":[]}]")
#guard refusedWith "at least one load case" (cert (mises "1") plane "[]")
#guard refusedWith "above the greatest" (cert (mises "1") plane
  "[{\"name\":\"a\",\"stress\":[[0,0,0]],\"factor\":[1,-1]}]")
#guard refusedWith "above 0" (cert (mises "0") plane (one "[0,0,0]"))
#guard refusedWith "above 0" (cert (mises "-5") plane (one "[0,0,0]"))
#guard refusedWith "required" (cert "\"criterion\":\"von-mises\"" plane (one "[0,0,0]"))
#guard refusedWith "at least one limit" (cert "\"criterion\":\"principal\"" plane (one "[0,0,0]"))
#guard refusedWith "not a field of" (cert (mises "1" ++ ",\"tension\":1") plane (one "[0,0,0]"))
#guard refusedWith "zero denominator" (cert (mises "1") plane (one "[\"1/0\",0,0]"))
#guard refusedWith "a name is given twice" (cert (mises "1") plane
  "[{\"name\":\"a\",\"stress\":[[0,0,0]]},{\"name\":\"a\",\"stress\":[[0,0,0]]}]")
#guard refusedWith "2 points" (cert (mises "1") plane
  "[{\"name\":\"a\",\"stress\":[[0,0,0]]},{\"name\":\"b\",\"stress\":[[0,0,0],[0,0,0]]}]")

/-- What a verified certificate gives an engineer: the von Mises stress at every point, for every
factor, over the real numbers. -/
example (V : VerifiedStressField) (hc : V.field.crit = .mises 200) {p : ℕ}
    (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) :
    (V.field.stress f p).vonMises ≤ (200 : ℚ) := V.vonMises_le hc hp hf

end Englib.Tests.StressField
