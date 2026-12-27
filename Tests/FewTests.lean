/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Validation.FewTests.Meaning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests: `few-tests-validation`, a bound over a whole domain from a few tests

Slopes with and without limits, on both sides; the claim at its exact limit and just beyond it;
tests that contradict the slopes; uncertain inputs; model errors; dimensionless groups; malformed
certificates; and the theorems used on a real function. Checked when `Tests` is built: `#guard`
fails the build if its Boolean is `false`.
-/

open Englib FewTests

namespace Englib.Tests.FewTests

/- The greatest rise, with a trend, a greatest slope, a forced rise. -/
#guard Slope.rise ⟨some 0, none⟩ 2 == none && Slope.rise ⟨some 0, none⟩ (-2) == some 0
#guard Slope.rise ⟨some (-3), some 3⟩ 2 == some 6 && Slope.rise ⟨some (-3), some 3⟩ (-2) == some 6
#guard Slope.rise ⟨some 1, some 3⟩ (-2) == some (-2) && Slope.rise ⟨none, none⟩ 0 == some 0
#guard Slope.riseIn ⟨some (-1), some 2⟩ (-5) 1 == some 5
#guard Slope.riseIn ⟨some 0, none⟩ (-5) 1 == none && Slope.riseIn ⟨some 0, none⟩ (-5) 0 == some 0
#guard !Slope.ok ⟨some 1, some 0⟩ && Slope.ok ⟨some 1, none⟩

/-- A certificate with one input from 0 to 10. -/
def cert (slopes tests rest : String) : String :=
  "{\"kind\":\"few-tests-validation\",\"inputs\":[{\"name\":\"x\",\"low\":0,\"high\":10" ++
  slopes ++ "}],\"tests\":[" ++ tests ++ "]," ++ rest ++ "}"
/-- A test at `x` that measures `v` within 1. -/
def at_ (x v : String) (more : String := "") : String :=
  "{\"at\":[" ++ x ++ "],\"measured\":" ++ v ++ ",\"uncertainty\":1" ++ more ++ "}"
/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyFewTestsJson s with | .ok _ => "" | .error e => e
def passes (s : String) : Bool := why s == ""
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
def trend : String := ",\"minSlope\":0"
def slope2 : String := ",\"minSlope\":-2,\"maxSlope\":2"

/- A trend: one test at the end is enough above, at the exact limit, and says nothing below. -/
#guard passes (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[0]")
#guard Cert.refusalOutcome (why (cert trend (at_ "10" "5") "\"high\":5.99,\"highProof\":[0]")) ==
  "not-proved"
#guard mentions (cert trend (at_ "10" "5") "\"low\":-100,\"lowProof\":[0]") "no bound at all"
#guard passes (cert trend (at_ "0" "5") "\"low\":4,\"lowProof\":[0]")
#guard mentions (cert trend (at_ "9.9" "5") "\"high\":6,\"highProof\":[0]") "no bound at all"
/- Beyond the domain is as good, for a trend. -/
#guard passes (cert trend (at_ "12" "5") "\"high\":6,\"highProof\":[0]")

/- A greatest slope: 2 tests at 2.5 and 7.5, the bound is 1 + 2 * 2.5. -/
def two : String := at_ "2.5" "0" ++ "," ++ at_ "7.5" "0"
#guard passes (cert slope2 two "\"high\":6,\"highProof\":[[0,5],0,1]")
#guard passes (cert slope2 two
  "\"high\":6,\"highProof\":[[0,5],0,1],\"low\":-6,\"lowProof\":[[0,5],0,1]")
#guard mentions (cert slope2 two "\"high\":6,\"highProof\":[[0,5],1,0]") "x from 0 to 5, test 1"
#guard mentions (cert slope2 two "\"high\":5.9,\"highProof\":[[0,5],0,1]") "only at most 6"
#guard mentions (cert slope2 two "\"high\":6,\"highProof\":[[0,5.1],0,1]") "x from 0 to 5.1"
#guard !passes (cert slope2 two "\"high\":6,\"highProof\":[0]")
/- A cut outside the cell does no harm: the parts still hold the cell, and one is larger. -/
#guard !passes (cert slope2 two "\"high\":6,\"highProof\":[[0,20],0,1]")
#guard passes (cert slope2 two "\"high\":36,\"highProof\":[[0,20],0,1]")

/-- A claim that is easy to meet. -/
def big : String := "\"high\":99,\"highProof\":[0]"
/- Tests that contradict the slopes are refused, whatever the claim. -/
#guard passes (cert trend (at_ "0" "5" ++ "," ++ at_ "10" "3") "\"high\":4,\"highProof\":[1]")
#guard mentions (cert trend (at_ "0" "5" ++ "," ++ at_ "10" "2.9") "\"high\":4,\"highProof\":[1]")
  "contradict"
#guard mentions (cert slope2 (at_ "2" "0" ++ "," ++ at_ "3" "4.1") big)
  "contradict"
/- With uncertain inputs the tests may agree at other inputs than those in `at`. -/
def wide : String := ",\"from\":[1.5],\"to\":[2.5]"
#guard mentions (cert slope2 (at_ "2" "0" wide ++ "," ++ at_ "3" "4.1") big)
  "give those in `at`"
#guard passes (cert slope2 (at_ "1.9" "0" wide ++ "," ++ at_ "3" "4.1") big)
/- Uncertain inputs widen the bound on both sides: 1 + 2 * (10 - 1.5). -/
#guard passes (cert slope2 (at_ "2" "0" wide) "\"high\":18,\"highProof\":[0]")
#guard !passes (cert slope2 (at_ "2" "0" wide) "\"high\":17.9,\"highProof\":[0]")
#guard mentions (cert slope2 (at_ "3" "0" wide) "\"high\":18,\"highProof\":[0]") "not between"

/- The error of a model: predicted less measured, both uncertainties. -/
def model (p : String) : String := at_ "5" "7" (",\"predicted\":" ++ p ++
  ",\"predictedUncertainty\":0.5")
def both (E : String) : String := "\"maxError\":" ++ E ++ ",\"highProof\":[0],\"lowProof\":[0]"
#guard passes (cert slope2 (model "7") (both "11.5"))
#guard mentions (cert slope2 (model "7") (both "11.4")) "only at most 11.5"
#guard passes (cert slope2 (model "6") (both "12.5"))
#guard mentions (cert slope2 (model "6") (both "12.4")) "only at least -12.5"
#guard mentions (cert slope2 (at_ "5" "7") (both "99")) "needs the value that the model predicts"
#guard mentions (cert slope2 (model "7") "\"high\":99,\"highProof\":[0]") "goes with maxError"
#guard mentions (cert slope2 (model "7") (both "99" ++ ",\"high\":99")) "not both"

/- Malformed certificates. -/
#guard mentions (cert trend "" "\"high\":6,\"highProof\":[0]") "tests: at least one"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6") "highProof: missing"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[]") "empty"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[0,0]") "after the end"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[[0,5],0]") "two parts"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[1]") "test 1, of 0 to 0"
#guard mentions (cert trend (at_ "10" "5") "\"high\":6,\"highProof\":[[1,5],0,0]") "names number 1"
#guard mentions (cert trend (at_ "10" "5") "\"highProof\":[0]") "no claim"
#guard mentions (cert trend (at_ "10,1" "5") "\"high\":6,\"highProof\":[0]") "expected 1 entries"
#guard mentions (cert trend (at_ "10" "5" ",\"form\":[9]") "\"high\":6,\"highProof\":[0]")
  "unknown field \"form\""
#guard mentions (cert ",\"minslope\":0" (at_ "10" "5") "\"high\":6,\"highProof\":[0]") "minslope"
#guard mentions (cert ",\"minSlope\":1,\"maxSlope\":0" (at_ "10" "5")
  "\"high\":6,\"highProof\":[0]")
  "no slope is allowed"
#guard mentions (cert trend "{\"at\":[10],\"measured\":5,\"uncertainty\":-1}"
  "\"high\":6,\"highProof\":[0]") "at least 0"

/- Groups: the Reynolds number of a pipe, in millimetres; the friction never rises with it. -/
def grouped (d claim : String) (extra : String := "") : String :=
  "{\"kind\":\"few-tests-validation\",\"inputs\":[{\"name\":\"v\",\"units\":\"m/s\",\"low\":1," ++
  "\"high\":2},{\"name\":\"D\",\"units\":\"mm\",\"low\":100,\"high\":200},{\"name\":\"nu\"," ++
  "\"units\":\"mm2/s\",\"low\":1,\"high\":1" ++ extra ++ "}],\"groups\":[{\"name\":\"Re\"," ++
  "\"exponents\":{\"v\":1,\"D\":1,\"nu\":-1},\"maxSlope\":0}],\"tests\":[{\"at\":[10," ++ d ++
  ",1],\"measured\":0.5,\"uncertainty\":0.1}]," ++ claim ++ "}"
#guard passes (grouped "10" "\"high\":0.6,\"highProof\":[0]")
#guard mentions (grouped "10.1" "\"high\":0.6,\"highProof\":[0]") "Re from 100000 to 400000"
#guard passes (grouped "40" "\"low\":0.4,\"lowProof\":[0]")
#guard mentions (grouped "10" "\"high\":0.6,\"highProof\":[0],\"units\":\"m\"") "dimensionless"
#guard mentions (grouped "10" "\"high\":0.6,\"highProof\":[0]" ",\"maxSlope\":1") "along the groups"
#guard mentions (grouped "0" "\"high\":0.6,\"highProof\":[0]") "positive"

/-! ### The theorems on a real function -/

/-- The assumption from the derivative: `sin x₀ + 2 x₁` has slopes in `[-1, 1]` and `[2, 2]`. -/
example : HasSlopes (n := 2) (fun j => if j = 0 then ⟨some (-1), some 1⟩ else ⟨some 2, some 2⟩)
    (Set.Icc 0 1) (fun x => Real.sin (x 0) + 2 * x 1) := by
  refine HasSlopes.of_deriv fun x _ j => ?_
  fin_cases j
  · refine ⟨by simpa using by fun_prop, fun t _ => ⟨Real.cos t, ?_, ?_, ?_⟩⟩
    · simpa using (Real.hasDerivAt_sin t).add_const (2 * x 1)
    · simpa using Real.neg_one_le_cos t
    · simpa using Real.cos_le_one t
  · refine ⟨by simpa using by fun_prop, fun t _ => ⟨2, ?_, by simp, by simp⟩⟩
    simpa using ((hasDerivAt_id t).const_mul 2).const_add (Real.sin (x 0))

/-- One test of a rising quantity at the worst corner bounds it everywhere. -/
def corner : Problem where
  n := 2
  slopes := #[⟨some 0, none⟩, ⟨some 0, none⟩]
  dom := #[(0, 1), (0, 1)]
  region := #[(0, 1), (0, 1)]
  tests := #[⟨#[1, 1], #[(1, 1), (1, 1)], 2, 3⟩]
  low := none
  high := some (3, .test 0)

example {f : (Fin 2 → ℝ) → ℝ} (hf : HasSlopes corner.slope (boxSet 2 corner.region) f)
    (h : f (fun _ => 1) = 5 / 2) : ∀ x ∈ boxSet 2 corner.dom, f x ≤ 3 := by
  have ht : ∀ t ∈ corner.tests, t.Holds 2 f := by
    intro t ht
    simp only [corner, List.mem_toArray, List.mem_singleton] at ht
    subst ht
    refine ⟨fun _ => 1, ⟨fun j => ?_, fun j => ?_⟩, by rw [h]; norm_num, by rw [h]; norm_num⟩ <;>
      fin_cases j <;> simp
  have := Problem.le_high (P := corner) (by decide +kernel) hf ht (H := 3) (p := .test 0) rfl
  intro x hx
  exact_mod_cast this x hx

/-- Tests that contradict the slopes are really refused: no such quantity exists. -/
def clash : Problem :=
  { corner with tests := corner.tests.push ⟨#[0, 0], #[(0, 0), (0, 0)], 4, 5⟩ }
#guard corner.check && !clash.check && !clash.agree

end Englib.Tests.FewTests
