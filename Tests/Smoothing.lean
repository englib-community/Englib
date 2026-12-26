/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Statistics.Smoothing.Meaning

/-!
# Tests: `smoothing-radius` and the binomial tail in integers

The bounds against known values, and what is refused. Checked when `Tests` is built.
-/

open Englib Statistics Smoothing

namespace Englib.Tests.Smoothing

/- The bound in integers is at least the exact probability, and very close to it. -/
#guard [(20, 3, 1 / 10), (200, 0, 1 / 50), (300, 40, 1 / 6), (50, 50, 1 / 3), (10, 4, 0),
    (7, 3, 1), (400, 30, 9 / 10)].all fun ((n, k, p) : Nat × Nat × Rat) =>
  let e := binomCdf n k p
  let u := binomCdfUp n k p
  decide (e ≤ u) && decide (u ≤ e * (1 + 1 / 10 ^ 9) + 1 / 10 ^ 20)
#guard tailOk 100000 2000 (3 / 100) (1 / 1000)
#guard !tailOk 100000 2000 (2 / 100) (1 / 1000)

/- Φ at 0, 1, 2 and 3 (0.5, 0.841344746, 0.977249868, 0.998650102), from above. -/
def close (n : Nat) (c v : Rat) : Bool :=
  match PhiUp n c with
  | some q => decide (v ≤ q) && decide (q ≤ v + 1 / 10 ^ 5)
  | none => false
#guard close 200 0 (1 / 2)
#guard close 200 1 (841344746 / 10 ^ 9)
#guard close 200 2 (977249868 / 10 ^ 9)
#guard close 200 3 (998650101 / 10 ^ 9)
#guard (PhiUp 4 3).isNone && (PhiUp 200 (-1)).isNone && (PhiUp 0 0).isNone

def json (hits radius : String) (more : String := "") : String :=
  "{\"kind\":\"smoothing-radius\",\"samples\":10000,\"hits\":" ++ hits ++ ",\"sigma\":0.5," ++
  "\"radius\":" ++ radius ++ ",\"bound\":0.03565,\"risk\":0.001" ++ more ++ "}"
def why (s : String) : String :=
  match Cert.verifySmoothingJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
#guard why (json "9700" "0.9") == ""
#guard mentions (json "9700" "0.91") "radius: it needs"
#guard mentions (json "9690" "0.9") "bound: if another answer"
#guard mentions (json "10001" "0.9") "hits"
#guard mentions (json "9700" "0") "above 0"
#guard mentions (json "9700" "0.9" ",\"cells\":1") "too few"

/- The meaning, for any classifier in any finite dimension. -/
example (V : Cert.VerifiedSmoothing) {f : EuclideanSpace ℝ (Fin 1000) → Bool}
    (hf : MeasurableSet (f ⁻¹' {true})) {x x' : EuclideanSpace ℝ (Fin 1000)}
    (hx : ‖x' - x‖ < V.radius) (hp : 1 - (V.bound : ℝ) ≤ prob f V.sigma x true) :
    1 / 2 < prob f V.sigma x' true :=
  V.needs hf hx hp

end Englib.Tests.Smoothing
