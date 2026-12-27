/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: mechanisms with tolerances

A piston on a line through the centre of its crank: a crank of 50 and a rod of 160 move it from 110
to 210. With ±0.1 on the crank and ±0.2 on the rod, from 109.7 to 210.3.
-/

open Englib Englib.Cert

namespace Englib.Tests.Mechanisms

/-- `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The message of a refusal (empty for an accepted certificate). -/
def refusal {α : Type} : Except String α → String
  | .ok _ => ""
  | .error e => e

/-- The slider-crank, with more fields for the pin of the crank and for the rod, and limits for
the piston. -/
def piston (pin rod limits : String) (more : String := "") : String :=
  refusal (verifyLinkageJson (
    "{\"kind\":\"linkage\",\"points\":[{\"name\":\"O\",\"fixed\":[0,0]}," ++
    "{\"name\":\"A\",\"around\":\"O\",\"at\":[50,0]" ++ pin ++ "}," ++
    "{\"name\":\"B\",\"start\":[210,0]}],\"links\":[{\"from\":\"A\",\"to\":\"B\"," ++
    "\"length\":160" ++ rod ++ "}],\"guides\":[{\"point\":\"B\",\"through\":[0,0]," ++
    "\"direction\":[1,0]}],\"turn\":{\"from\":0,\"to\":360},\"startWithin\":2," ++
    "\"limits\":[{\"name\":\"x\",\"type\":\"position\",\"points\":[\"B\"]," ++
    "\"direction\":[1,0]," ++ limits ++ "}]" ++ more ++ "}"))

/-- A tolerance. -/
def tolerance (t : String) : String := ",\"tolerance\":" ++ t

#guard piston "" "" "\"min\":109.99,\"max\":210.01" == ""
#guard piston (tolerance "0.1") (tolerance "0.2") "\"min\":109.68,\"max\":210.32" == ""
#guard has (piston (tolerance "0.1") (tolerance "0.2") "\"max\":210.29") "nearly"
#guard has (piston (tolerance "0.1") (tolerance "0.2") "\"max\":209.5") "broken"
-- Tolerances that mean nothing.
#guard has (piston (tolerance "-0.1") "" "\"max\":211") "negative"
#guard has (piston (tolerance "50") "" "\"max\":300") "no length"
#guard has (piston "" (tolerance "50") "\"max\":300") "quarter"

/-- What an accepted certificate says: every mechanism within the tolerances turns all around, and
keeps every limit. -/
example (V : VerifiedLinkage) (hf : V.to = V.from_ + 360) (ℓ : Fin V.n → ℝ) (h : V.Within ℓ) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧ (∀ θ, X (θ + 2 * Real.pi) = X θ) ∧
      ∀ θ, V.GoodAt (V.valuesOf ℓ) θ (X θ) := by
  obtain ⟨X, h1, h2, h3, -⟩ := V.repeats_within h hf
  exact ⟨X, h1, h2, h3⟩

end Englib.Tests.Mechanisms
