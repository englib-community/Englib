/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Beams and frames

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Beams and frames -/

/-- Invented timber beam (N, mm): accepted at 10 N/mm², refused at 5 N/mm². -/
example :
    let beam (stress : ℚ) : Beam.Design :=
      ⟨.simple, 4000, 2, 1000, 11000, 200000000 / 3, 100, stress, 16⟩
    (beam 10).Check ∧ ¬ (beam 5).Check := by
  decide +kernel

/-- The check is about beams that exist, and bounds their deflection. -/
example (d : Beam.Design) (h : d.Check) (hs : d.support = .cantilever) :
    ∃ v s M V : ℝ → ℝ,
      Beam.Cantilever (d.modulus * d.inertia) d.span d.uniform d.point v s M V ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ d.span → v x ≤ d.deflection := by
  obtain ⟨v, s, M, V, hb⟩ := Beam.exists_cantilever (d.modulus * d.inertia) d.span d.uniform d.point
  have hf : (0 : ℝ) < d.fibre := by exact_mod_cast h.1.2.2.2.2.2
  exact ⟨v, s, M, V, hb, fun x h0 hx =>
    (Beam.Design.cantilever_ok h hs hb h0 hx (y := 0) (by simpa using hf.le)).2⟩

/-- A cantilever of length 10 with the load 8 at its end: the fixing moment is 80. -/
example :
    let F : Frame 2 1 := ⟨![0, 10], ![0, 0], ![0], ![1]⟩
    let s (m : ℚ) : Frame.State 2 1 := ⟨![0], ![8], ![m], ![0], ![0, 0], ![8, -8], ![m, 0]⟩
    F.Equilibrium (s 80) ∧ ¬ F.Equilibrium (s 79) ∧
      F.StrengthOK (s 80) ⟨![1], ![8], ![80], ![0]⟩ ∧
      ¬ F.StrengthOK (s 80) ⟨![1], ![8], ![79], ![0]⟩ := by
  decide +kernel

/-! ## Plastic collapse of plane frames -/

/-- An integer as a JSON rational. -/
def jr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- A row of JSON rationals. -/
def jrow (xs : List Int) : String := "[" ++ ",".intercalate (xs.map jr) ++ "]"

/-- A cantilever of length 10 (bending strength 40, axial 100, shear 100) under the pattern 1
down at its tip: static factor 4 with its fixing moment 40, mechanism a hinge at the base. -/
def cantileverCollapse (factor fy ms required : Int) (motion : List (List Int)) : String :=
  "{\"kind\":\"frame-collapse\",\"coords\":[" ++ jrow [0, 0] ++ "," ++ jrow [10, 0] ++
  "],\"loads\":[" ++ jrow [0, 0, 0] ++ "," ++ jrow [0, -1, 0] ++ "],\"reactions\":[" ++
  jrow [0, fy, ms] ++ "," ++ jrow [0, 0, 0] ++ "]," ++
  "\"supports\":[{\"node\":0,\"restrained\":[true,true,true]}]," ++
  "\"members\":[{\"u\":0,\"v\":1,\"fx\":" ++ jr 0 ++ ",\"fy\":" ++ jr fy ++
  ",\"ms\":" ++ jr ms ++ ",\"me\":" ++ jr 0 ++ ",\"axial\":" ++ jr 100 ++
  ",\"shear\":" ++ jr 100 ++ ",\"bending\":" ++ jr 40 ++ ",\"bound\":" ++ jr 0 ++
  "}],\"factor\":" ++ jr factor ++ ",\"required\":" ++ jr required ++ ",\"motion\":[" ++
  ",".intercalate (motion.map jrow) ++ "]}"

/-- The mechanism: the tip goes down 10 and turns by -1, the base does not move. -/
def hingeAtBase : List (List Int) := [[0, 0, 0], [0, -10, -1]]

/- Accepted, with the collapse factor exactly 4 (static and kinematic). -/
#guard match Cert.verifyFrameCollapseJson
    (cantileverCollapse 4 4 40 3 hingeAtBase) with
  | .ok V => V.μ == 4 && V.upper == 4
  | .error _ => false

/- Refused: the required factor 5 is above the static factor 4. -/
#guard (Cert.verifyFrameCollapseJson
  (cantileverCollapse 4 4 40 5 hingeAtBase)).toBool == false

/- Refused: a static factor 5 with the forces of 4 does not balance. -/
#guard (Cert.verifyFrameCollapseJson
  (cantileverCollapse 5 4 40 3 hingeAtBase)).toBool == false

/- Refused: at factor 5 the fixing moment 50 is above the bending strength 40. -/
#guard (Cert.verifyFrameCollapseJson
  (cantileverCollapse 5 5 50 3 hingeAtBase)).toBool == false

/- Refused: the mechanism moves the fixed base. -/
#guard (Cert.verifyFrameCollapseJson
  (cantileverCollapse 4 4 40 3 [[1, 0, 0], [0, -10, -1]])).toBool == false

/- Refused: the pattern does no positive work on the motion. -/
#guard (Cert.verifyFrameCollapseJson
  (cantileverCollapse 4 4 40 3 [[0, 0, 0], [0, 10, 1]])).toBool == false

/-- The static theorem, from any verified certificate: no motion the supports allow takes more
work from `required` times the pattern than the members dissipate. -/
example (V : Cert.VerifiedFrameCollapse) (v : Frame.Motion V.frame.n) (hv : V.frame.Fixed v) :
    (V.req : ℝ) * V.patternWork v ≤ ∑ j, V.frame.frame.dissipation v V.frame.capacity j :=
  V.carries v hv
