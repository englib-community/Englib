/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: mechanisms with tolerances, wanted paths, extreme values, four-bar linkages

A piston on a line through the centre of its crank: a crank of 50 and a rod of 160 move it from 110
to 210. With ±0.1 on the crank and ±0.2 on the rod, from 109.7 to 210.3. It is farthest at 0° and
nearest at 180°.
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

-- The ends of the stroke: 210 at 0°, that is at 360°, and 110 at 180°.
#guard piston "" "" "\"max\":210.01,\"reaches\":209.99,\"between\":[355,365]" == ""
#guard piston "" "" "\"min\":109.99,\"reaches\":110.01,\"between\":[175,185]" == ""
#guard has (piston "" "" "\"max\":210.01,\"reaches\":209.99,\"between\":[10,20]") "0°"
#guard has (piston "" "" "\"max\":210.01,\"reaches\":210.005,\"between\":[355,365]") "greatest"
#guard has (piston "" "" "\"min\":109,\"max\":211,\"reaches\":210,\"between\":[0,9]") "either"
#guard has (piston "" "" "\"max\":211,\"reaches\":210") "together"

/-- A wanted path of the piston. -/
def path (within corners : String) (more : String := "") : String :=
  piston "" "" "\"max\":211" (",\"paths\":[{\"name\":\"w\",\"point\":\"B\",\"within\":" ++ within ++
    ",\"corners\":" ++ corners ++ more ++ "}]")

#guard path "0.01" "[[110,0],[210,0]]" == ""
#guard has (path "0.01" "[[110,0],[209,0]]") "too far"
#guard path "0.01" "[[110,0],[209,0]]" ",\"between\":[90,270]" == ""
#guard has (path "0.99" "[[110,1],[210,1]]") "too far"
-- A place for each angle: at 180° the piston is at 110, not at 210.
#guard path "13" "[[0,210,0],[90,155,0],[180,110,0]]" == ""
#guard has (path "10" "[[0,110,0],[180,210,0]]") "too far"
-- Paths that mean nothing.
#guard has (path "1" "[]") "corners"
#guard has (path "1" "[[110,0]]") "corners"
#guard has (path "-1" "[[110,0],[210,0]]") "negative"
#guard has (path "1" "[[110,0],[110,0]]") "same"
#guard has (path "1" "[[90,110,0],[90,210,0]]") "order"

/-- What an accepted certificate says of paths and extreme values, for every mechanism within the
tolerances. -/
example (V : VerifiedLinkage) (hf : V.to = V.from_ + 360) (ℓ : Fin V.n → ℝ) (h : V.Within ℓ) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧ (∀ θ, V.GoodAt (V.valuesOf ℓ) θ (X θ)) ∧
      (∀ w ∈ V.paths, ∀ θ, w.val.Says θ (X θ)) ∧ ∀ r ∈ V.reaches, r.val.Says X := by
  obtain ⟨X, h1, -, h2, h3, h4, -⟩ := V.follows_within h hf
  exact ⟨X, h1, h2, h3, h4⟩

/-- What an accepted certificate says: every mechanism within the tolerances turns all around, and
keeps every limit. -/
example (V : VerifiedLinkage) (hf : V.to = V.from_ + 360) (ℓ : Fin V.n → ℝ) (h : V.Within ℓ) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧ (∀ θ, X (θ + 2 * Real.pi) = X θ) ∧
      ∀ θ, V.GoodAt (V.valuesOf ℓ) θ (X θ) := by
  obtain ⟨X, h1, h2, h3, -⟩ := V.repeats_within h hf
  exact ⟨X, h1, h2, h3⟩

/-! ## The four-bar linkage

Crank 1, coupler 5, rocker 5, pivots 7 apart: `1 + 7 < 5 + 5`. With pivots 9 apart the crank reaches
every angle, but `1 + 9 = 5 + 5`: at 180° all pivots lie on one line. -/

example : FourBar.Turns 1 5 5 7 :=
  (FourBar.turns_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    ⟨by norm_num, by norm_num⟩

example : ¬ FourBar.Turns 3 5 5 9 := fun h => by
  have := (FourBar.turns_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
  norm_num at this

example : ∃ θ C, FourBar.Closes 1 5 5 9 θ C ∧ FourBar.Flat 1 9 θ C :=
  FourBar.exists_flat_of_eq
    ((FourBar.turns_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      ⟨by norm_num, by norm_num⟩) (Or.inl (by norm_num))

/-- Grashof's theorem for four given lengths: no link turns. -/
example : ¬ (FourBar.Turns 3 5 5 9 ∨ FourBar.Turns 5 5 9 3 ∨ FourBar.Turns 5 9 3 5 ∨
    FourBar.Turns 9 3 5 5) := fun h => by
  have := (FourBar.grashof (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
  norm_num at this

end Englib.Tests.Mechanisms
