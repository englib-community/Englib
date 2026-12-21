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

/-! ## Robust frames: alternate load paths and capacity design -/

/-- Forces of a member `(fy, ms, me)` (no horizontal force, no axial force) as JSON. -/
def jforce (fy ms me : Int) : String :=
  "{\"fx\":" ++ jr 0 ++ ",\"fy\":" ++ jr fy ++ ",\"ms\":" ++ jr ms ++ ",\"me\":" ++ jr me ++
  ",\"bound\":" ++ jr 0 ++ "}"

/-- A scenario: its name, removed members, the load down at node 1, reactions at nodes 0 and 2
`(vertical, moment)`, and member forces. -/
def jscenario (name : String) (removed : List Nat) (load : Int) (r0 r2 : Int × Int)
    (forces : List String) : String :=
  "{\"name\":\"" ++ name ++ "\",\"removed\":" ++ toString removed ++ ",\"loads\":[" ++
  jrow [0, 0, 0] ++ "," ++ jrow [0, -load, 0] ++ "," ++ jrow [0, 0, 0] ++ "],\"reactions\":[" ++
  jrow [0, r0.1, r0.2] ++ "," ++ jrow [0, 0, 0] ++ "," ++ jrow [0, r2.1, r2.2] ++
  "],\"forces\":[" ++ ",".intercalate forces ++ "]}"

/-- A beam of two spans of 10, fixed at both ends (nodes 0 and 2), bending strength 40. -/
def twoSpans (scenarios : List String) : String :=
  "{\"kind\":\"frame-removal\",\"coords\":[" ++ jrow [0, 0] ++ "," ++ jrow [10, 0] ++ "," ++
  jrow [20, 0] ++ "],\"supports\":[{\"node\":0,\"restrained\":[true,true,true]}," ++
  "{\"node\":2,\"restrained\":[true,true,true]}],\"members\":[" ++
  ",".intercalate ([(0, 1), (1, 2)].map fun (u, v) => "{\"u\":" ++ toString u ++ ",\"v\":" ++
    toString v ++ ",\"axial\":" ++ jr 100 ++ ",\"shear\":" ++ jr 100 ++ ",\"bending\":" ++
    jr 40 ++ "}") ++ "],\"scenarios\":[" ++ ",".intercalate scenarios ++ "]}"

/-- Intact, load 4: fixed-end moments 10, mid-span moment 10. -/
def intact : String :=
  jscenario "intact" [] 4 (2, 10) (2, -10) [jforce 2 10 10, jforce (-2) (-10) (-10)]

/-- Without the right span, load 4: the left span is a cantilever with fixing moment 40. -/
def withoutRight : String :=
  jscenario "without the right span" [1] 4 (4, 40) (0, 0) [jforce 4 40 0, jforce 0 0 0]

/- Accepted: the beam stands intact and without its right span. -/
#guard match Cert.verifyFrameRemovalJson (twoSpans [intact, withoutRight]) with
  | .ok V => V.scenarios.length == 2
  | .error _ => false

/- Refused: the removed span still carries the intact forces. -/
#guard (Cert.verifyFrameRemovalJson (twoSpans [jscenario "bad" [1] 4 (2, 10) (2, -10)
  [jforce 2 10 10, jforce (-2) (-10) (-10)]])).toBool == false

/- Refused: without the right span, the load 5 needs a fixing moment 50, above 40. -/
#guard (Cert.verifyFrameRemovalJson (twoSpans [jscenario "heavy" [1] 5 (5, 50) (0, 0)
  [jforce 5 50 0, jforce 0 0 0]])).toBool == false

/-- The same beam for capacity design: shear strength `shear`, overstrength `γ = num / 4`, and a
joint at node 1 with the given columns, beams and ratio. -/
def ductile (shear γ4 : Int) (cols beams : List Nat) (ratio : Int) : String :=
  "{\"kind\":\"frame-ductile\",\"coords\":[" ++ jrow [0, 0] ++ "," ++ jrow [10, 0] ++ "," ++
  jrow [20, 0] ++ "],\"members\":[" ++
  ",".intercalate ([(0, 1), (1, 2)].map fun (u, v) => "{\"u\":" ++ toString u ++ ",\"v\":" ++
    toString v ++ ",\"axial\":" ++ jr 100 ++ ",\"shear\":" ++ jr shear ++ ",\"bending\":" ++
    jr 40 ++ "}") ++ "],\"overstrength\":{\"num\":" ++ toString γ4 ++ ",\"den\":4}," ++
  "\"joints\":[{\"node\":1,\"columns\":" ++ toString cols ++ ",\"beams\":" ++ toString beams ++
  ",\"ratio\":" ++ jr ratio ++ "}]}"

/- Accepted: `2 × 5/4 × 40 = 100 ≤ 10 × 10`, and at node 1, `1 × 40 ≤ 40`. -/
#guard (Cert.verifyFrameDuctileJson (ductile 10 5 [0] [1] 1)).toBool
/- Refused: shear strength 9, `100 > 90`. -/
#guard (Cert.verifyFrameDuctileJson (ductile 9 5 [0] [1] 1)).toBool == false
/- Refused: the joint asks the columns to be twice as strong as the beams. -/
#guard (Cert.verifyFrameDuctileJson (ductile 10 5 [0] [1] 2)).toBool == false
/- Refused: member 1 is at node 1 but not listed. -/
#guard (Cert.verifyFrameDuctileJson (ductile 10 5 [0] [] 1)).toBool == false
/- Refused: a negative overstrength factor. -/
#guard (Cert.verifyFrameDuctileJson (ductile 10 (-5) [0] [1] 1)).toBool == false

/-- With the certificate, shear never reaches its strength before bending. -/
example (V : Cert.VerifiedFrameDuctile) {s : Frame.State V.n V.m} (h : V.frame.Equilibrium s)
    (j : Fin V.m) (hs : |s.ms j| ≤ V.γ * V.capacity.bending j)
    (he : |s.me j| ≤ V.γ * V.capacity.bending j) : |V.frame.shear s j| ≤ V.capacity.shear j :=
  V.shear_le h j hs he
