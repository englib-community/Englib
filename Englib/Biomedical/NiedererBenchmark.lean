/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.NiedererBenchmark.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The N-version cardiac electrophysiology benchmark of Niederer et al. (2011)

S. A. Niederer et al., "Verification of cardiac tissue electrophysiology simulators using an
N-version benchmark", *Phil. Trans. R. Soc. A* 369 (2011) 4331–4351, define one problem solved
by eleven codes: the monodomain equations with the ten Tusscher and Panfilov (2006) epicardial
cell model on a slab of `20 × 7 × 3` mm, fibres along the long side, zero flux on every face,
stimulated in a `1.5` mm cube at one corner (Tables 1–3, Figure 1). There is no exact solution:
the codes are compared with each other, through the activation time (`0` mV upon first
activation, Section 3f) at the points `P1`–`P9`, along the line from `P1` to `P8` (Figure 2),
and over the slab, for the space steps `0.5`, `0.2`, `0.1` mm and the time steps `0.05`,
`0.01`, `0.005` ms.

This module states the problem's parameters, in the units of Table 3, and proves the values a
code must use:
* the monodomain conductivities are the intracellular and extracellular ones in series,
  `σ = σ_i σ_e / (σ_e + σ_i)`: `527/3950 ≈ 0.1334` S m⁻¹ along the fibres and
  `114/6475 ≈ 0.01761` S m⁻¹ across, below both of their parts;
* the line from `P1` to `P8`, the diagonal of the slab, is `√458 ≈ 21.4` mm long, the length of
  the axis of Figure 2.

## Main statements

* `NiedererBenchmark.sigmaLong_eq`, `NiedererBenchmark.sigmaTrans_eq`: **the monodomain
  conductivities**.
* `NiedererBenchmark.harmonic_lt_left`, `NiedererBenchmark.harmonic_lt_right`: **in series,
  below each part**: using `σ_i` or `σ_e` alone overestimates the conductivity.
* `NiedererBenchmark.diagonal_sq`, `NiedererBenchmark.diagonal_bounds`: **`|P1 P8|² = 458`**,
  between `21.4²` and `21.5²`.
* `NiedererBenchmark.refinement_ratio`: **`0.2 / 0.1 = 2`**.

## Implementation notes

The positions of `P1` and `P8` are read from Figure 1(b) (the corner of the stimulated cube and
the opposite corner); the paper gives no coordinates for `P2`–`P9`, so they are not stated
here. The units of Table 3 are those of the paper: `χ` in mm⁻¹, `C_m` in μF mm⁻², `σ` in
S m⁻¹ (equal to mS mm⁻¹, the unit of Eq. (3.1)), the stimulus in μA cm⁻³. The cell model, its
initial state (Table 2) and the results of the eleven codes are not stated here.

## Tags

cardiac electrophysiology, benchmark, N-version, monodomain, code verification, ten Tusscher

## Summary

- Contents: the N-version cardiac electrophysiology benchmark of Niederer et al. 2011: slab,
  stimulus, `χ`, `C_m`, monodomain conductivities, space and time steps, points `P1` and `P8`
- Results: **the monodomain conductivities `527/3950` and `114/6475` S m⁻¹, below their parts;
  the `P1`–`P8` line of `√458 ≈ 21.4` mm**

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib

namespace NiedererBenchmark

/-- **The monodomain conductivity along the fibres**: `0.17 · 0.62 / 0.79 = 527/3950` S m⁻¹. -/
theorem sigmaLong_eq : sigmaLong = 527 / 3950 := by
  norm_num [sigmaLong, harmonic, sigmaIL, sigmaEL]

/-- **The monodomain conductivity across the fibres**: `0.019 · 0.24 / 0.259 = 114/6475`
S m⁻¹. -/
theorem sigmaTrans_eq : sigmaTrans = 114 / 6475 := by
  norm_num [sigmaTrans, harmonic, sigmaIT, sigmaET]

/-- **Two conductivities in series conduct less than the first.** -/
theorem harmonic_lt_left {si se : ℚ} (hi : 0 < si) (he : 0 < se) : harmonic si se < si := by
  unfold harmonic
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hi hi]

/-- **Two conductivities in series conduct less than the second.** -/
theorem harmonic_lt_right {si se : ℚ} (hi : 0 < si) (he : 0 < se) : harmonic si se < se := by
  unfold harmonic
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos he he]

/-- **The squared length of the line from `P1` to `P8`**: `20² + 7² + 3² = 458` mm². -/
theorem diagonal_sq : (List.zipWith (fun a b => (b - a) ^ 2) p1 p8).sum = 458 := by
  norm_num [p1, p8]

/-- **`21.4 < |P1 P8| < 21.5`** mm, squared: the axis of Figure 2 ends at `21.4`. -/
theorem diagonal_bounds : (214 / 10 : ℚ) ^ 2 < 458 ∧ (458 : ℚ) < (215 / 10) ^ 2 := by
  norm_num

/-- **The refinement ratio of the two finest space steps**: `0.2 / 0.1 = 2`. -/
theorem refinement_ratio : fineSpacings.1 / fineSpacings.2 = 2 := by
  norm_num [fineSpacings]

end NiedererBenchmark

end Englib
