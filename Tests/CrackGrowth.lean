/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: a crack that grows by Paris' law (`crack-growth`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if its
Boolean is `false`.

Hand solution (D. Roylance, *Fatigue*, MIT course 3.11, 2001, problem 6): a central crack of half
length 0.1 mm in a wide plate reaches 2.5 mm after `2 (100 − 20) / (10⁻¹¹ · 950³ · π^1.5) ≈ 3351`
cycles of 950 MPa.
-/

open Englib.Cert Englib.CrackGrowth

namespace Englib.Tests.CrackGrowth

/-- The cycles that a certificate proves, if it passes. -/
def cyclesOf (s : String) : Option Nat :=
  (verifyCrackGrowthJson s).toOption.bind fun V => V.data.total.map (· / parts)

/-- Whether a certificate is refused with a message that contains `t`. -/
def refusedWith (t s : String) : Bool :=
  match verifyCrackGrowthJson s with
  | .ok _ => false
  | .error e => (e.splitOn t).length > 1

/-- The plate of the hand solution, with other members replaced. -/
def plate (cycles : Nat := 3300) (geometry : String := "{\"const\":1}") (c : String := "1e-11")
    (first : String := "[1e-4,1e-4]") (critical : String := "25e-4") (more : String := "") :
    String :=
  s!"\{\"kind\":\"crack-growth\",\"geometry\":{geometry},\"stressRange\":[900,950],\
  \"constant\":[{c},{c}],\"exponent\":[3,3],\"firstSize\":{first},\"criticalSize\":{critical},\
  \"cycles\":{cycles}{more}}"

/-- Whether the number of cycles is between two numbers. -/
def between (o : Option Nat) (a b : Nat) : Bool := o.any fun n => a ≤ n && n ≤ b

-- below the 3351 cycles by hand, within 1 %; closer with smaller steps
#guard between (cyclesOf plate) 3317 3351
#guard between (cyclesOf (plate (more := ",\"step\":\"1/2000\""))) 3345 3351
#guard refusedWith "not proved: the critical size may be reached after 33" (plate (cycles := 3400))
-- a factor of 2 on the constant halves the cycles
#guard between (cyclesOf (plate (cycles := 1600) (c := "2e-11"))) 1658 1676
-- the geometry factor 1.1 divides them by 1.331
#guard between (cyclesOf (plate (cycles := 2400) (geometry := "{\"const\":1.1}"))) 2492 2518
-- 0 cycles need no growth law to be proved, and are accepted
#guard (cyclesOf (plate (cycles := 0))).isSome

/-- A geometry factor read in a table of the crack size, from 0 to 2 mm. -/
def tableTo2 := "{\"op\":\"table\",\"args\":[{\"input\":0}],\
  \"points\":[[0,1],[\"2/1000\",1]]}"

#guard refusedWith "outside a table" (plate (geometry := tableTo2))
#guard (cyclesOf (plate (cycles := 3000) (geometry := tableTo2) (critical := "2e-3"))).isSome
#guard refusedWith "input 1 is not given" (plate (geometry := "{\"input\":1}"))
#guard refusedWith "is not above the greatest first size" (plate (critical := "1e-4"))
#guard refusedWith "is above the second" (plate (first := "[2e-4,1e-4]"))
#guard refusedWith "above 0" (plate (first := "[0,1e-4]"))
#guard refusedWith "above 0" (plate (c := "0"))
#guard refusedWith "factor that may not be above 0" (plate (geometry := "{\"const\":-1}"))
#guard refusedWith "both or none" (plate (more := ",\"toughness\":100"))
#guard refusedWith "step" (plate (more := ",\"step\":0"))
-- at 2.5 mm the greatest stress intensity is 1000 √(π 0.0025) ≈ 88.6
#guard (cyclesOf (plate (more := ",\"maxStress\":[1000,1000],\"toughness\":89"))).isSome
#guard refusedWith "toughness" (plate (more := ",\"maxStress\":[1000,1000],\"toughness\":88"))

/-- What a verified certificate gives an engineer: the size of the crack after 3300 cycles. -/
example (V : VerifiedCrackGrowth) (h : V.data.cycles = 3300) {a : ℕ → ℝ} (ha : V.data.History a) :
    a 3300 ≤ V.data.critical := V.size_le ha 3300 h.ge

end Englib.Tests.CrackGrowth
