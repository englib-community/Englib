/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# The N-version cardiac electrophysiology benchmark of Niederer et al. (2011): definitions

The definitions of `Englib.Biomedical.NiedererBenchmark` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib

namespace NiedererBenchmark

/-- The slab, `20 × 7 × 3` mm, fibres along the 20 mm side (Table 3). -/
def dimensions : List Rat := [20, 7, 3]

/-- The edge of the stimulated cube at one corner, `1.5` mm (Table 3). -/
def stimulusEdge : Rat := 3 / 2

/-- The duration of the stimulus, `2` ms (Table 3). -/
def stimulusDuration : Rat := 2

/-- The stimulus current, `50 000` μA cm⁻³ (Table 3). -/
def stimulusAmplitude : Rat := 50000

/-- The surface-to-volume ratio `χ`, `140` mm⁻¹ (Table 3; also `1400` cm⁻¹ or `0.14` μm⁻¹). -/
def chi : Rat := 140

/-- The membrane capacitance `C_m`, `0.01` μF mm⁻² (Table 3; also `1` μF cm⁻²). -/
def capacitance : Rat := 1 / 100

/-- Intracellular conductivity along the fibres, `0.17` S m⁻¹ (Table 3). -/
def sigmaIL : Rat := 17 / 100

/-- Intracellular conductivity across the fibres, `0.019` S m⁻¹ (Table 3). -/
def sigmaIT : Rat := 19 / 1000

/-- Extracellular conductivity along the fibres, `0.62` S m⁻¹ (Table 3). -/
def sigmaEL : Rat := 62 / 100

/-- Extracellular conductivity across the fibres, `0.24` S m⁻¹ (Table 3). -/
def sigmaET : Rat := 24 / 100

/-- The monodomain conductivity from an intracellular and an extracellular one,
`σ = σ_i σ_e / (σ_e + σ_i)` (Table 3): the two in series. -/
def harmonic (si se : Rat) : Rat := si * se / (se + si)

/-- The monodomain conductivity along the fibres, `0.17 · 0.62 / 0.79` S m⁻¹. -/
def sigmaLong : Rat := harmonic sigmaIL sigmaEL

/-- The monodomain conductivity across the fibres, `0.019 · 0.24 / 0.259` S m⁻¹. -/
def sigmaTrans : Rat := harmonic sigmaIT sigmaET

/-- The three space steps of the benchmark, `0.5`, `0.2` and `0.1` mm (Table 3). -/
def spacings : List Rat := [1 / 2, 1 / 5, 1 / 10]

/-- The three PDE time steps of the benchmark, `0.05`, `0.01` and `0.005` ms (Table 3). -/
def timeSteps : List Rat := [1 / 20, 1 / 100, 1 / 200]

/-- The two finest space steps, `0.2` and `0.1` mm, whose ratio `2` is the refinement ratio of
the grid convergence index. -/
def fineSpacings : Rat × Rat := (1 / 5, 1 / 10)

/-- The activation threshold, `0` mV upon first activation (Section 3f). -/
def threshold : Rat := 0

/-- `P1`, the corner of the stimulated cube, at the origin (mm, Figure 1). -/
def p1 : List Rat := [0, 0, 0]

/-- `P8`, the corner opposite `P1` (mm, Figure 1): the end of the line of Figure 2. -/
def p8 : List Rat := [20, 7, 3]

/-- The benchmark's set-up parameters, by name, in the units of Table 3. -/
def setup : List (String × Rat) :=
  [("length", 20), ("width", 7), ("height", 3), ("stimulusEdge", stimulusEdge),
    ("stimulusDuration", stimulusDuration), ("stimulusAmplitude", stimulusAmplitude),
    ("chi", chi), ("capacitance", capacitance), ("sigmaLong", sigmaLong),
    ("sigmaTrans", sigmaTrans)]

/-- `v` is within the relative tolerance `tol` of `e`: `|v − e| ≤ tol |e|`. -/
def Near (tol v e : Rat) : Prop := (v - e).abs ≤ tol * e.abs

instance (tol v e : Rat) : Decidable (Near tol v e) := by unfold Near; infer_instance

end NiedererBenchmark

end Englib
