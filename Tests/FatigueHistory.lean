/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: rainflow count and fatigue damage of a load history (`fatigue-history`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if its
Boolean is `false`, and `decide` goals are checked by the kernel.

Hand solution: 0, 100, 20, 80, 0 repeated holds the cycles 20–80 and 0–100; with the life
`2 · 10¹² / S³` a million repeats give the damage `(10⁶ + 216000) · 10⁶ / (2 · 10¹²) = 0.608`.
-/

open Englib Englib.Cert Englib.FatigueHistory

namespace Englib.Tests.FatigueHistory

/-! ## The count -/

-- samples on the way up or down, and equal neighbours, are no turning points
example : Rainflow.turning [0, 40, 40, 100, 60, 20, 50, 80, 80, 0, 0] =
    ([0, 100, 20, 80, 0] : List Int) := by decide

example : Rainflow.cycles true [0, 100, 20, 80, 0] =
    (([(20, 80)], [(100, 0), (0, 100)]) : List (Int × Int) × List (Int × Int)) := by
  decide +kernel

-- once, and not repeated: a residue that grows and then falls
example : Rainflow.cycles false [0, 1, -2, 3, -3, 2] =
    (([], [(2, -3), (-3, 3), (3, -2), (-2, 1), (1, 0)]) :
      List (Int × Int) × List (Int × Int)) := by decide +kernel

-- one value: no cycle
example : Rainflow.cycles true [5, 5, 5] = (([], []) : List (Int × Int) × List (Int × Int)) := by
  decide +kernel

/-! ## Certificates -/

/-- The damage over the limit of a certificate, if it passes. -/
def shareOf (s : String) : Option Rat :=
  (verifyFatigueHistoryJson s).toOption.bind fun V => damageShare V.data

/-- Whether a certificate is refused with a message that contains `t`. -/
def refusedWith (t s : String) : Bool :=
  match verifyFatigueHistoryJson s with
  | .ok _ => false
  | .error e => (e.splitOn t).length > 1

/-- A power law. -/
def law := "{\"stress\":\"range\",\"constant\":2000000000000,\"slope\":3,\"range\":[40,400]}"

/-- A certificate: loads, repeats, scale, curve, and the other members. -/
def cert (loads : String := "[0,100,20,80,0]") (more : String := ",\"repeats\":1000000")
    (curve : String := law) (below : String := "as-least") (mean : String := "\"none\"")
    (limit : String := "1") : String :=
  s!"\{\"kind\":\"fatigue-history\",\"loads\":{loads}{more},\"curve\":{curve},\
  \"belowCurve\":\"{below}\",\"meanStress\":{mean},\"limit\":{limit}}"

/-- `a ≤ x ≤ a + 10⁻⁸`. -/
def near (o : Option Rat) (a : Rat) : Bool :=
  match o with
  | some x => a ≤ x && x ≤ a + 1 / 100000000
  | none => false

-- 0.608 exactly (every stress is on the grid), and the limit reached exactly at 1644736 repeats
#guard near (shareOf (cert)) (608 / 1000)
#guard near (shareOf (cert (more := ",\"repeats\":1000000,\"scale\":[0.9,1.1]"))) (809248 / 1000000)
#guard refusedWith "at most 951 repeats" (cert (more := ",\"repeats\":1000,\"scale\":[0.5,1.2]")
  (limit := "0.001"))
-- a history that happens once: two halves of 0–100 and the cycle 20–80, the same here
#guard near (shareOf (cert (more := "") (limit := "0.000001"))) (608 / 1000)
-- amplitudes: 50 and 30 instead of 100 and 60, the first on the curve, the second below it
#guard near (shareOf (cert (curve := law.replace "range\",\"c" "amplitude\",\"c")
  (more := ",\"repeats\":1000000"))) ((125000 + 64000) / 2000000)
#guard near (shareOf (cert (curve := law.replace "range\",\"c" "amplitude\",\"c")
  (below := "no-damage"))) (125000 / 2000000)
-- Goodman with strength 500 and mean stress 50 in both cycles: stresses over 0.9
#guard near (shareOf (cert (mean := "\"goodman\",\"strength\":500"))) (608 / 729)
-- a mean stress below 0 gives no benefit
#guard near (shareOf (cert (loads := "[0,-100,-20,-80,0]")
  (mean := "\"goodman\",\"strength\":500"))) (608 / 1000)

/-- Two points of the same power law. -/
def points := "{\"stress\":\"range\",\"points\":[[50,16000000],[60,\"250000000000/27000\"],\
  [100,2000000]]}"

-- at the points of the curve, the points give the power law
#guard near (shareOf (cert (curve := points))) (608 / 1000)

#guard refusedWith "above the greatest stress 90" (cert (curve := law.replace "400" "90"))
#guard refusedWith "not below the strength 45" (cert (mean := "\"goodman\",\"strength\":45"))
#guard refusedWith "the damage 1.216" (cert (more := ",\"repeats\":2000000"))
#guard refusedWith "two different values" (cert (loads := "[3,3,3]"))
#guard refusedWith "two different values" (cert (loads := "[]"))
#guard refusedWith "least first" (cert (more := ",\"scale\":[2,1]"))
#guard refusedWith "least first" (cert (more := ",\"scale\":[0,1]"))
#guard refusedWith "at least 1" (cert (more := ",\"repeats\":0"))
#guard refusedWith "above 0" (cert (limit := "0"))
#guard refusedWith "zero denominator" (cert (loads := "[1,\"1/0\"]"))
#guard refusedWith "required for the law" (cert (mean := "\"goodman\""))
#guard refusedWith "as-least" (cert (below := "ignore"))
#guard refusedWith "either points" (cert (curve := "{\"stress\":\"range\",\"slope\":3}"))
#guard refusedWith "curve.points[0] and [1]"
  (cert (curve := "{\"stress\":\"range\",\"points\":[[50,1000],[60,2000]]}"))
#guard refusedWith "at least two points"
  (cert (curve := "{\"stress\":\"range\",\"points\":[[50,1000]]}"))
#guard refusedWith "above the greatest" (cert (curve := law.replace "[40,400]" "[400,40]"))

/-- What a verified certificate gives an engineer: the damage at every stress per unit of load in
its range. -/
example (V : VerifiedFatigueHistory) (h1 : V.data.scaleLo = 9 / 10) (h2 : V.data.scaleHi = 11 / 10)
    (h3 : V.data.limit = 1) : V.data.damage 1 ≤ 1 := by
  have := V.damage_le (a := 1) (by rw [h1]; norm_num) (by rw [h2]; norm_num)
  rwa [h3, Rat.cast_one] at this

end Englib.Tests.FatigueHistory
