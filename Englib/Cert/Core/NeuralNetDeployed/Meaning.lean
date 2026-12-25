/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetDeployed
public import Englib.Cert.Core.NeuralNetFloatGap.Meaning
public import Englib.Cert.Core.NeuralNetProof.Meaning
public import Englib.Cert.Core.NeuralNetQuantGap.Meaning
public import Englib.Core.NeuralNet.Deployed

/-!
# NeuralNetDeployed: what a verified one means

The theorems about verified `relu-deployed` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main definitions

* `Cert.Deployment.Runs`: `y` may be the output of the deployed network at the input `x`.

## Main statements

* `Cert.VerifiedReluDeployed.holds`, `Cert.VerifiedReluDeployed.holds_any`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- `y` may be the output of the deployed network at the input `x`: in floating point, any run that
the model allows (`EvalF`: every rounding, every order of the sums); in integers, the dequantised
output of the integer network on the quantised input. -/
def Deployment.Runs (x y : List ℚ) : Deployment → Prop
  | .float V => EvalF V.P V.I.net x y
  | .integers V => y = deq (qgOut V.net V.I.s V.I.z).1 (qgOut V.net V.I.s V.I.z).2
      (qEval V.R (V.net.map (·.Q)) (quantIn V.R V.I x))

/-- **The deployed outputs are within the gaps of the exact ones**, at every input of the box. -/
theorem Deployment.near (D : Deployment) {x y : List ℚ} (hx : InBox D.lo D.hi x)
    (hy : D.Runs x y) : Near y (eval D.net x) D.gap := by
  cases D with
  | float V => exact V.near hx hy
  | integers V =>
    have h : y = _ := hy
    rw [h]
    exact V.near hx

namespace VerifiedReluDeployed

variable (V : VerifiedReluDeployed)

/-- The deployed outputs are within the gaps of the network of the proof. -/
theorem near {x y : List ℚ} (hx : InBox V.P.Q.lo V.P.Q.hi x) (hy : V.D.Runs x y) :
    Near y (eval V.P.Q.net x) V.D.gap := by
  obtain ⟨h1, h2, h3⟩ := V.same
  rw [← h1]
  exact V.D.near (by rw [h2, h3]; exact hx) hy

/-- **Every claim holds for the network as deployed**: for every input `x` of the box that meets the
input constraints, and every output `y` that the deployed network may give at `x`,
`objective · y ≤ bound` for each claim. With `anyOf` there is no such claim: see `holds_any`. -/
theorem holds {x y : List ℚ} (hx : InBox V.P.Q.lo V.P.Q.hi x)
    (hP : Farkas.InPoly V.P.X.A V.P.X.b x) (hy : V.D.Runs x y) :
    ∀ cd ∈ V.claims, dot cd.1 y ≤ cd.2 :=
  Deployed.claims_of_near (V.near hx hy) V.covers.1 (V.P.holds hx hP)

/-- **At least one claim of `anyOf` holds for the network as deployed**, at every input `x` of the
input set and for every output `y` that the deployed network may give at `x`. -/
theorem holds_any (ha : V.any ≠ []) {x y : List ℚ} (hx : InBox V.P.Q.lo V.P.Q.hi x)
    (hP : Farkas.InPoly V.P.X.A V.P.X.b x) (hy : V.D.Runs x y) :
    ∃ v ∈ V.any, v.Holds x y := by
  have hc := V.covers.2
  refine Deployed.any_of_near (V.near hx hy) hc (V.P.holds_any (fun h => ha ?_) hx hP)
  rw [h] at hc
  revert hc
  cases V.any <;> simp [Deployed.anyOk]

end VerifiedReluDeployed

end Englib.Cert
